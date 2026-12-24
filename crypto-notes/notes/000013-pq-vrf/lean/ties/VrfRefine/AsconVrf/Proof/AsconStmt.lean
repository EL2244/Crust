import VrfRefine.AsconVrf.Proof.Params
/-! # What the model reads for a statement -/
noncomputable section
namespace VrfRefine.AsconVrf.Fn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el Lawful lanes bitsOf Words words_lawful)
open Vrf.Ascon (Lane State)
open Vrf
variable {s : Size} (H : Tables s)
/-- The matrix that a digest expands to. -/
def mat (d : Dg) : AsconVrf.Mat := Keys.rows fun n => ctr H d n.val
/-- What is read for a public key. -/
def readOf (pk : AsconVrf.PK) : Block × AsconVrf.Mat × AsconVrf.Mat :=
  (state (shake H .point (str pk.1)), mat H (shake H .first (str pk.1)), mat H (shake H .second (str pk.1 ++ str pk.2.1)))
def pointOf (pk : AsconVrf.PK) (x : Slice U8) : Block := state (shake H .input (key pk ++ text x))
theorem stmt_eq (k x y) : stmt H k x y =
    ⟨keyAt (bytes k.val), x, y, readOf H (keyAt (bytes k.val)), pointOf H (keyAt (bytes k.val)) x, ()⟩ := by
  simp only [stmt, Frame.stmt, AsconVrf.run, Keys.Expand.read, Keys.Expand.hash, Keys.stream, val_via, val_bind, val_pure, val_call,
    val_map, val_each, Core.left, Core.right]
  rfl
theorem eval_eq (pk : (model s).PK) (k x) : val H ((model s).eval pk k x) =
    some (str (shake H .output (claim text (keyAt pk.1) x (AsconVrf.fn k (pointOf H (keyAt pk.1) x))))) := by
  rfl
/-- The public key of k from a point and two maps. -/
def build {T : Keys.Stages} (c : T.C) (a : T.A₁) (b : T.P₁ → T.A₂) (r : T.S) (k : T.K) : T.PK := (r, T.one c a k, T.two c (b (T.one c a k)) k)
theorem val_build {T : Keys.Stages} {Z G : Type} {V : Z → Type} (X : Keys.Expand T V) (R : G → Type) (g r k) :
    val g (X.commit R r k) = build (g (.inl (.inl (.point r)))) (val (fun z => g (.inr z)) (X.x₁ (g (.inl (.inl (.first r))))))
      (fun p => val (fun z => g (.inr z)) (X.x₂ (g (.inl (.inl (.second r p)))))) r k := by
  rw [Keys.Expand.commit, val_bind, val_bind, val_bind, val_bind, val_bind, Core.right, Core.right, val_via, val_via]
  rfl
/-- The public key of k under the seed r. -/
def commitOf (r : Vrf.Math.Bits 128) (k : Keys.Key) : AsconVrf.PK :=
  build (T := AsconVrf.T) (state (shake H .point (str r))) (mat H (shake H .first (str r))) (fun p => mat H (shake H .second (str r ++ str p))) r k
theorem opens_commit (r k) : AsconVrf.T.Opens (readOf H (commitOf H r k)) (commitOf H r k) k := by
  have (T : Keys.Stages) (c a b r k) : T.Opens (c, a, b (build c a b r k).2.1) (build c a b r k) k := ⟨rfl, rfl⟩
  exact this AsconVrf.T _ _ (fun p => mat H (shake H .second (str r ++ str p))) r k
theorem fixed_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) {h : (z : Z') → Prog Z V (V' z)}
    (hh : ∀ z, Common.NoDraw (h z)) (p : Prog Z' V' α) : Common.fixed g (p.via h) = Common.fixed (fun z => val g (h z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (fixed_bind_val g (hh z) _).trans (ih _)
theorem plain_layer (z) : Common.NoDraw (layer s text z) := by
  rcases z with ((((_ | _ | _) | _) | (z | _)) | _)
  any_goals exact fun _ => trivial
  cases z <;> exact fun _ => trivial
theorem plain_commit {Z Z' In : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand AsconVrf.T V') {e : (z : Z') → Prog Z V (V' z)}
    (he : ∀ z, Common.NoDraw (e z)) (h₁ : ∀ d, Common.NoDraw (X.x₁ d)) (h₂ : ∀ d, Common.NoDraw (X.x₂ d)) (r k) :
    Common.NoDraw (AsconVrf.run (In := In) e (X.commit _ r k)) :=
  noDraw_via (fun | .inl _ => fun _ => trivial | .inr z => noDraw_via (fun _ => noDraw_call _) (he z))
    (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_bind (noDraw_call _) fun d => noDraw_via (fun _ => noDraw_call _) (h₁ d))
      fun _ => noDraw_bind (noDraw_bind (noDraw_call _) fun d => noDraw_via (fun _ => noDraw_call _) (h₂ d)) fun _ => noDraw_pure _)
attribute [local irreducible] Common.NoDraw in
theorem plain_keygen (P : Cipher.Params) (r k) : Common.NoDraw
    (AsconVrf.run (In := Slice U8) (AsconVrf.shared P) (AsconVrf.expand.commit (fun _ => Block) r k)) :=
  plain_commit _ (Sum.rec (fun _ => noDraw_call _) (·.elim)) AsconVrf.plain_stream AsconVrf.plain_stream r k
theorem draw_two {Z α β γ : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) (q : PMF β) (f : α → β → Prog Z V γ)
    (h : ∀ a b, Common.NoDraw (f a b)) : Common.fixed g (do let a ← Common.sample p; let b ← Common.sample q; (·, b) <$> f a b) =
      p.bind fun a => q.map fun b => (val g (f a b), b) :=
  congrArg p.bind (funext fun a => congrArg q.bind (funext fun b => by
    show Common.fixed g ((·, b) <$> f a b) = _
    rw [fixed_map, fixed_eq_val g (h a b), PMF.pure_map]; rfl))
theorem val_run {Z Z' In : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand AsconVrf.T V') (e : (z : Z') → Prog Z V (V' z))
    (g r k) : val g (AsconVrf.run (In := In) e (X.commit _ r k)) =
      let g' z := val (fun z => g (.inr z)) (e z)
      build (g (.inl (.inl (.point r)))) (val g' (X.x₁ (g (.inl (.inl (.first r))))))
        (fun p => val g' (X.x₂ (g (.inl (.inl (.second r p)))))) r k := by
  rw [AsconVrf.run, val_via, val_build]
  simp only [val_via, val_call, Core.left, Core.right]
theorem val_stream (d) : val (fun z => val (fun z => val H (layer s text (.inl (.inr z)))) (AsconVrf.shared (PP s) z)) (AsconVrf.expand.x₁ d) =
    mat H d := by
  simp only [Keys.stream, val_via, val_call, val_map, val_each, Core.left]
  rfl
theorem val_commit (r k) : val (fun z => val H (layer s text (.inl z)))
    (AsconVrf.run (In := Slice U8) (AsconVrf.shared (PP s)) (AsconVrf.expand.commit (fun _ => Block) r k)) = commitOf H r k := by
  rw [val_run, commitOf]
  exact congrArg₂ (build _ · · r k) (val_stream H _) (funext fun p => val_stream H _)
attribute [local irreducible] Common.NoDraw in
theorem keygen_eq : Common.fixed H (model s).keygen = (Common.unif _).bind fun r => (Common.unif Keys.Key).map fun k =>
    (⟨key (commitOf H r k), by simp [key]⟩, k) := by
  simp only [AsconVrf.crate, fixed_map, fixed_via H plain_layer, Core.left, fixed_via _ fun _ => noDraw_call _, val_call]
  rw [draw_two _ _ _ _ (plain_keygen (PP s)), PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun k => ?_)
  rw [Function.comp_apply, val_commit]
  rfl
end VrfRefine.AsconVrf.Fn
