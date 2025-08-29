// Implementation of variables(expr variables and type variables share this definition)
pub struct Var {
  name: String
} derive(Show, Eq, Hash)

// Type ::= 
//         X
//         Top
//         Bot
//         All(X~)T~ -> T
pub enum Type {
  TyVar(Var) // Type variable
  TyTop // Top
  TyBot // Bottom
  TyFun(Array[Var], Array[Type], Type) // Function type: ALl(X~)T~ -> R
} derive(Show, Eq, Hash)

// Expr ::= 
//         X
//         fun[X~](x~:T~)e
//         e[T~](e~)
pub enum Expr {
  EVar(Var) // Variable
  EAbs(Array[Var], Array[(Var, Type)], Expr) // Abstraction: fun[X~](x~:T~)e
  EAbsI(Array[Var], Array[Var], Expr) // Abstraction without parameter types: fun[X~](x~)e (Type of parameter should be inferred via context)
  EApp(Expr, Array[Type], Array[Expr]) // Application: e[T~](e~)
  EAppI(Expr, Array[Expr]) // Application without type arguments: e(e~) (Type arguments should be inferred via context)
  ELet(Var, Expr, Expr) // let x = e1 in e2
} derive(Show, Eq, Hash)

// Check subtyping
fn subtype(x: Type, y: Type) -> Bool {
  match (x, y) {
    (_, TyTop) => true // T <: Top (S-Top)
    (TyBot, _) => true // Bot <: T (S-Bot)
    (TyVar(a), TyVar(b)) => a == b // X <: X (S-Refl)
    (TyFun(_, r, s), TyFun(_, t, u)) => subtype(s, u) && subtypes(t, r) // S <: U, T~ <: R~ then All(X~)R~ -> S <: All(X~)T~ -> U, (S-Fun) 
    _ => false
  }
}

// Assistant function, check subtyping between arrays
fn subtypes(x: Array[Type], y: Array[Type]) -> Bool {
  if (x.length() != y.length()) { return false }
  loop (x[:], y[:]) {
    ([xi, ..xl], [yi, ..yl]) => {
      if (!subtype(xi, yi)) { return false }
        continue (xl, yl)
      }
    ([], []) => { true }
    (_, _) => { false }
  }
}

// Calculate greatest lower bound (meet) between 2 types: &
impl BitAnd for Type with land(s, t) {
  match(s, t) {
    (TyFun(xs, v, p), TyFun(xt, w, q)) => 
      if (xs == xt) { TyFun(xs, v.zip(w).map(z => z.0 | z.1), p & q) } else { TyBot }
    (s, t) => {
      if (subtype(s, t)) { s }
      else if (subtype(t, s)) { t }
      else { TyBot }
    }
  }
}

// Calculate least upper bound (join) between 2 types: |
impl BitOr for Type with lor(s, t) {
  match (s, t) {
    (TyFun(xs, v, p), TyFun(xt, w, q)) => 
      if (xs == xt) { TyFun(xs, v.zip(w).map(z => z.0 & z.1), p | q) } else { TyTop }
    (s, t) => {
      if (subtype(s, t)) { t }
      else if (subtype(t, s)) { s }
      else { TyTop }
    }
  }
}

// Core rules
// The core rules for subtyping indicate that when a type assertion should be added into the context.
// However, we are implementing "Local Type Inference", so these rules will be updated to achieve the goals.
// We meet substitution here.

// substitution: [T~/X~]
fn mk_subst(vars: Array[Var], typs: Array[Type]) -> Map[Var, Type] {
  Map::from_array(vars.zip(typs))
}

// apply substitution [T~/X~]R
fn Type::app_subst(self: Self, subst: Map[Var, Type]) -> Type {
  match self {
    TyVar(v) => subst.get(v).unwrap_or(self)
    TyFun(xs, ss, t) => { // All(X~)S~ -> T
      // Substitution means that we replace some type variables with concrete types
      // In function type, X~ are the type variables bounding the function, which cannot be substituted
      // So we should rename them first, which equals to ignoring them
      let ts = subst.iter().filter(kv => !xs.contains(kv.0)) |> Map::from_iter
      let new_ss = ss.map(s => s.app_subst(ts))
      let new_t = t.app_subst(ts)
      TyFun(xs, new_ss, new_t)
    }
    _ as t => t
  }
}

// Promotion S ↑v T
fn Type::promote(self: Self, v: Set[Var]) -> Type {
  match self {
    TyVar(tv) => {
      if (v.contains(tv)) { TyTop } else { self }
    }
    TyFun(xs, ss, t) => {
      // Same as applying substitution
      let new_v = v.iter().filter(vi => !xs.contains(vi)) |> Set::from_iter
      let new_ss = ss.map(s => s.demote(new_v))
      let new_t = t.promote(new_v)
      TyFun(xs, new_ss, new_t)
    }
    _ as t => t // (VU-Top and VU-Bot)
  }
}

// Demotion S ↓v T
fn Type::demote(self: Self, v: Set[Var]) -> Type {
  match self {
    TyVar(tv) => {
      if (v.contains(tv)) { TyBot } else { self }
    }
    TyFun(xs, ss, t) => {
      let new_v = v.iter().filter(vi => !xs.contains(vi)) |> Set::from_iter
      let new_ss = ss.map(s => s.promote(new_v))
      let new_t = t.demote(new_v)
      TyFun(xs, new_ss, new_t)
    }
    _ as t => t
  }
}

// Constraint
// A constraint is a map: (Xi, (Si, Ti)) means Si <: Xi <: Ti
struct Subtype {
  lower: Type
  upper: Type
}
struct Constraints(Map[Var, Subtype])

fn Constraints::empty() -> Constraints {
  Constraints(Map::new())
}

// Merge two constraints
fn Constraints::intersect(self: Self, other: Constraints) -> Constraints {
  let new_map = self.inner().copy()
  for t in other.inner() {
    let (k, { lower: s1, upper: s2 }) = t;
    if (new_map.contains(k)) {
      let { lower: o1, upper: o2 } = new_map.get(k).unwrap()
      new_map[k] = { lower: o1 & s1, upper: o2 | s2 }
    } else {
      new_map[k] = { lower: s1, upper: s2 }
    }
  }
  Constraints(new_map)
}

// Add a constraint
fn Constraints::set(self: Self, x: Var, rel: Subtype) -> Constraints {
  let new_map = self.inner().copy();
  new_map[x] = rel;
  Constraints(new_map)
}

// Every subtyping relations like S <: T which exists in program may have an effect on type variables X~
fn genConstraint(rel: Subtype, xs: Array[Var], v: Set[Var]) -> Constraints {
  match rel {
    // Bot <: Top implies no constraints, it is trivial
    { lower: TyBot, upper: TyTop } => Constraints::empty()
    // X <: S implies constraints on X
    { lower: TyVar(x), upper: s } => { // x <: S, S ↑v T
      if (xs.contains(x)) {
        let t = s.demote(v);
        Constraints::empty().set(x, { lower: TyBot, upper: t })
      } else {
        Constraints::empty()
      }
    }
    // S <: X, same as X <: S
    { lower: s, upper: TyVar(x) } => { // S <: x, S ↓v T
      if (xs.contains(x)) {
        let t = s.promote(v);
        Constraints::empty().set(x, { lower: t, upper: TyTop })
      } else {
        Constraints::empty()
      }
    }
    // All(X~)S~ -> T1 <: All(Y~)S~ -> T2
    // Means Y~ <: X~, T1 <: T2
    // May affect every type variable in X~(or Y~)
    { lower: TyFun(xa, sa, ta), upper: TyFun(xb, sb, tb) } => { // All(X~)S~ -> T <: All(Y~)S~ -> T
      if (xa == xb) {
        let c1 = sa.zip(sb).map(z => genConstraint({ lower: z.1, upper: z.0 }, xa, v))
        let c2 = genConstraint({ lower: ta, upper: tb }, xa, v)
        c1.fold((acc, elem) => elem.intersect(acc), init=c2)
      } else {
        Constraints::empty()
      }
    }
    _ => Constraints::empty()
  }
}

// Variance solve the problem of choosing the upper bound or lower bound of a constrained type variable
enum Variance {
  Covariant
  Contravariant
  Invariant
  Constant
} derive(Show, Eq)

fn Type::getVariance(self: Self, x: Var) -> Variance {
  match self {
    TyTop => Constant
    TyBot => Constant
    TyVar(v) => {
      if (v == x) { Invariant } else { Constant }
    }
    TyFun(_, ss, t) => {
      let var_ss = ss.map(s => s.getVariance(x))
      let var_t = t.getVariance(x)
      var_ss.fold((acc, v) => {
        match (acc, v) {
          (Constant, _) => v
          (_, Constant) => acc
          (Covariant, Covariant) => Covariant
          (Contravariant, Contravariant) => Contravariant
          (Covariant, Contravariant) => Invariant
          (Contravariant, Covariant) => Invariant
          (_, Invariant) => Invariant
          (Invariant, _) => Invariant
        }
      }, init=var_t)
    }
  }
}

fn solve(self : Constraints, ty : Type) -> Map[Var, Type]? {
  let subst = self.inner().iter().map(fn (p) {
    let (x, rel) = p;
    let l = rel.lower
    let r = rel.upper
    match ty.getVariance(x) {
      Covariant | Constant => (x, Some(l))
      Contravariant => (x, Some(r))
      Invariant => if l == r { (x, Some(l)) } else { (x, None) }
    }
  })
  if (subst.iter().all(kv => (kv.1 != None))) {
    Some(subst.iter().map(kv => (kv.0, kv.1.unwrap())) |> Map::from_iter)
  } else {
    None
  }
}

// Type context
struct Context {
  vars: Map[Var, Type]
  tyvars: Set[Var]
}

fn Context::empty() -> Context {
  { vars: Map::new(), tyvars: Set::new() }
}
  
fn Context::addVars(self: Self, xt: Array[(Var, Type)]) -> Context {
  for p in xt {
    self.vars[p.0] = p.1;
  }
  self
}

fn Context::addTyVars(self: Self, xt: Array[Var]) -> Context {
  for x in xt {
    self.tyvars.add(x);
  }
  self
}

fn Context::getVar(self: Self, x: Var) -> Type? {
  self.vars.get(x)
}

suberror SynthesisError

fn synthesis(expr: Expr, cxt: Context) -> Type raise { // infer the type of given expressions
  match expr {
    EVar(x) => match cxt.getVar(x) {
      Some(t) => t // Gamma -> x => T
      None => raise SynthesisError
    }
    EAbs(xs, ts, body) => { // fun[X~](x~:T~)e
      let new_cxt = cxt.addTyVars(xs).addVars(ts) // Gamma, X~, x~:T~
      let bodyTy = synthesis(body, new_cxt); // Gamma, X~, x~:T~ -> e => R
      TyFun(xs, ts.map(xt => xt.1), bodyTy) // Gamma, X~, x~:T~ -> e => R -> fun[X~](x~:T~)e => All(X~)T~ -> R
    }
    EApp(f, ts, ps) => { // f[T~](e~)
      let fnty = synthesis(f, cxt); // Gamma -> f => All(X~)S~ -> R
      match fnty {
        TyFun(xs, ss, r) => { // All(X~)S~ -> R
          let subst = mk_subst(xs, ts) // [T~/X~]
          let paramsTy = ss.map(s => s.app_subst(subst)) // [T~/X~]S~
          let checkRes = ps.zip(paramsTy).fold((acc, z) => acc && check(z.0, z.1, cxt), init=true) // Gamma -> e~ <= [T~/X~]S~, checking function all is valid
          if (checkRes) {
            r.app_subst(subst) // Gamma -> e[T~]e~ => [T~/X~]R
          } else {
            raise SynthesisError
          }
        }
        _ => raise SynthesisError
      }
    }
    EAppI(f, ps) => { // f(e~) Do not give type annotations, inference, QI DONG!
      let fnty = synthesis(f, cxt); // Gamma -> f => All(X~)S~ -> R
      match fnty {
        TyFun(xs, ts, r) => { // All(X~)S~ -> R
          let paramsTy = ps.map(p => synthesis(p, cxt)) // Get the type of arguments
          let cs = paramsTy.zip(ts).map(z => genConstraint(Subtype::{ lower: z.0, upper: z.1 }, xs, Set::new())) // Type of arguments should be subtype of params
          let constraints = cs.fold((acc: Constraints, c: Constraints) => acc.intersect(c), init=Constraints::empty()) // Generate constraints and merge them
          let sigma = constraints.solve(r) // Solve the constraints, get a substitution(ans of missing type arguments)
          sigma.map(s => r.app_subst(s)).unwrap_or(TyBot) // Gamma -> f(e~) => [sigma]R
        } // In a word, using types of arguments to infer the missing type arguments(annotations)
        _ => raise SynthesisError
      }
    }
    ELet(x, e1, e2) => {
      let e1Ty = synthesis(e1, cxt);
      let e2Ty = synthesis(e2, cxt.addVars([(x, e1Ty)]));
      e2Ty
    }
    _ => raise SynthesisError
  }
}

fn check(expr: Expr, expTy: Type, cxt: Context) -> Bool raise {
  match (expr, expTy) {
    (EVar(v), t) => 
      match cxt.getVar(v) {
        Some(s) => subtype(s, t) // Gamma -> x <= T if Gamma -> x => S and S <: T
        None => false
      }
    (EAbs(xs, ts, body), TyFun(e_xs, e_ts, r)) => { // Check: fun[X~](x~:T~)e All(X~)T~ -> R
      if (xs == e_xs) {
        subtypes(e_ts, ts.map(t => t.1)) && check(body, r, cxt.addTyVars(xs).addVars(ts))
      } else {
        false
      }
    }
    (EAbsI(xs, ts, body), TyFun(e_xs, e_ts, r)) => { // Check: fun[X~](x~)e All(X~)T~ -> R
      if (xs == e_xs) {
        check(body, r, cxt.addTyVars(xs).addVars(xs.zip(e_ts).map(z => (z.0, z.1))))
      } else {
        false
      }
    }
    (EApp(f, ts, ps), t) => { // Check: f[T~](e~) T
      let fnty = synthesis(f, cxt); // f => All(X~)S~ -> R
      match fnty {
        TyFun(xs, ss, r) => {
          let subst = mk_subst(xs, ts) // [T~/X~]
          let paramsTy = ss.map(s => s.app_subst(subst)) // [T~/X~]S~ 
          let checkParams = ps.zip(paramsTy).fold((acc, z) => acc && check(z.0, z.1, cxt), init=true)
          checkParams && subtype(r.app_subst(subst), t) // [T~/X~]R <: T
        }
        TyBot => true
        _ => false
      }
    }
    (EAppI(f, ps), t) => { // Check: f(e~) T
      let fnty = synthesis(f, cxt);
      match fnty {
        TyFun(xs, ss, r) => {
          let paramsTy = ps.map(p => synthesis(p, cxt))
          let cs = paramsTy.zip(ss).map(z => genConstraint(Subtype::{ lower: z.0, upper: z.1 }, xs, Set::new()))
          let constraints = cs.fold((acc: Constraints, c: Constraints) => acc.intersect(c), init=Constraints::empty())
          let sigma = constraints.solve(r)
          sigma.map(s => subtype(r.app_subst(s), t)).unwrap_or(false)
        }
        TyBot => true
        _ => false
      }
    }
    (ELet(x, e1, e2), t) => {
      let e1Ty = synthesis(e1, cxt);
      check(e2, t, cxt.addVars([(x, e1Ty)]))
    }
    _ => false
  }
}