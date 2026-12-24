import Vrf.Hash.Walk.Proof.Fixed
import Vrf.Hash.Walk.Proof.Tools
/-! The random oracle as a free table with programmed points: secrets S, leaves L, indices I and outputs O. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Function
open scoped ENNReal
variable {X Msg : Type} (s : Shape)
abbrev Pos := Fin s.k × s.Idx
abbrev Cell (Msg : Type) := (Pos s ⊕ Pos s) ⊕ (Fin s.k × Msg) ⊕ Msg
structure World (X Msg : Type) where
  (g : X → Node) (salt : Half) (L : Pos s → Node) (seed : Node) (S : Pos s → Node) (I : Fin s.k × Msg → Node) (O : Msg → Node)
theorem pos_unif (hk : 0 < s.k) : (unif Node).map (pos s.h) = unif s.Idx := by
  have h : s.h ≤ 32 := (Nat.pow_le_pow_iff_right (by decide)).1 ((Nat.le_mul_of_pos_left _ hk).trans s.small)
  have e : 256 ^ 32 = 2 ^ (256 - s.h) * 2 ^ s.h := by rw [← pow_add, Nat.sub_add_cancel (by omega)]; norm_num
  convert unif_map_of_prod (((Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv).trans
    ((finCongr e).trans (finProdFinEquiv.symm.trans (Equiv.prodComm ..)))) using 2
  funext y; rfl
theorem cut_unif : (unif Node).map (cut 16 ·) = unif Half :=
  unif_map_of_prod (A := Node) (Fin.appendEquiv 16 16).symm

variable {s} (e : Point s.k (Key s) Msg ↪ X) (ω : World s X Msg)
namespace World
def pk : Key s := (ω.salt, top (M := Id) (fun p => ω.g (e p)) (fun j i => ω.L (j, i)) s.kind)
def idx (m : Msg) (j : Fin s.k) : s.Idx := pos s.h (ω.I (j, m))
def met (m : Msg) (j : Fin s.k) : Half := cut 16 (ω.S (j, ω.idx m j))
def proof (m : Msg) : Proof s := fun j => (ω.met m j, path (M := Id) (fun p => ω.g (e p)) (fun j i => ω.L (j, i)) s.kind j (ω.idx m j))
def val : Cell s Msg → Node := Sum.elim (Sum.elim ω.S ω.L) (Sum.elim ω.I ω.O)
def pt : Cell s Msg → Point s.k (Key s) Msg
  | .inl (.inl c) => .secret ω.seed (addr s c.1 c.2)
  | .inl (.inr c) => .leaf ω.salt (addr s c.1 c.2) (cut 16 (ω.S c))
  | .inr (.inl c) => .index (ω.pk e) c.1 c.2 (if s.hides then before (ω.met c.2) c.1 else 0)
  | .inr (.inr m) => .output (ω.pk e) m (ω.met m)
theorem pt_inj : Injective (ω.pt e) := by
  rintro ((c | c) | c | c) ((c' | c') | c' | c') h <;> simp only [pt] at h <;> injection h
  · rw [addr_pair s (c := c) (c' := c') ‹_›]
  · rw [addr_pair s (c := c) (c' := c') ‹_›]
  · rw [show c = c' from Prod.ext ‹_› ‹_›]
  · rw [show c = c' from ‹_›]
/-- The programmed oracle. -/
def hash : X → Node := extend (e ∘ ω.pt e) ω.val ω.g
theorem hash_pt (c) : ω.hash e (e (ω.pt e c)) = ω.val c := (e.injective.comp (ω.pt_inj e)).extend_apply ..
theorem hash_off {x} (h : ¬ ∃ c, e (ω.pt e c) = x) : ω.hash e x = ω.g x := extend_apply' _ _ _ h
abbrev H (p : Point s.k (Key s) Msg) : Node := ω.hash e (e p)
theorem par_eq : par (M := Id) (ω.H e) = par (M := Id) fun p => ω.g (e p) := by
  funext _ _ l r; exact ω.hash_off e fun ⟨c, h⟩ => by rcases c with (c | c) | c | c <;> cases e.injective h
theorem secret_eq (j i) : secretI s (ω.H e) ω.seed j i = cut 16 (ω.S (j, i)) := congrArg (cut 16 ·) (ω.hash_pt e (.inl (.inl (j, i))))
theorem leaf_eq : leafI s (ω.H e) ω.seed ω.salt = fun j i => ω.L (j, i) := by
  funext j i; show ω.H e (.leaf _ _ (secretI s _ _ j i)) = _; rw [secret_eq]; exact ω.hash_pt e (.inl (.inr (j, i)))
theorem key_eq : keyI s (ω.H e) ω.seed ω.salt = ω.pk e := by
  refine Prod.ext rfl ?_
  show top (M := Id) (ω.H e) (leafI s (ω.H e) ω.seed ω.salt) s.kind = top (M := Id) (fun p => ω.g (e p)) (fun j i => ω.L (j, i)) s.kind
  rw [leaf_eq]
  generalize s.kind = κ; cases κ
  · simp only [top, par_eq]
    exact ω.hash_off e fun ⟨c, h⟩ => by rcases c with (c | c) | c | c <;> cases e.injective h
  · rfl
theorem index_eq (m j) : indexI s (ω.H e) (ω.pk e) m j (before (ω.met m) j) = ω.idx m j :=
  congrArg (pos s.h) (ω.hash_pt e (.inr (.inl (j, m))))
theorem met_eq (m) : metI s (ω.H e) ω.seed (ω.pk e) m = ω.met m :=
  meets_eq s _ _ _ _ _ (fun j => by rw [index_eq, secret_eq]; rfl) _ _
theorem eval_eq (m) : eval (M := Id) s (ω.H e) ω.seed (ω.pk e) m = ω.O m := by
  show ω.H e (.output _ _ (metI s _ _ _ m)) = _; rw [met_eq]; exact ω.hash_pt e (.inr (.inr m))
theorem prove_eq (m) : prove (M := Id) s (ω.H e) ω.seed (ω.pk e) m = ω.proof e m := by
  rw [Walk.prove_eq, met_eq]; funext j
  rw [index_eq, show (ω.pk e).1 = ω.salt from rfl, leaf_eq]; simp only [proof, path, par_eq]
end World

/-- A uniform oracle is a programmed one, with uniform and independent parts. -/
theorem mean_world [Fintype X] [Fintype Msg] (seed : Node) (salt : Half) (F : (X → Node) → ℝ≥0∞) :
    mean (unif (X → Node)) F = mean (unif _) fun g => mean (unif _) fun L => mean (unif _) fun S => mean (unif _) fun I =>
      mean (unif _) fun O => F (World.hash e ⟨g, salt, L, seed, S, I, O⟩) := by
  let w (g : X → Node) (v : Cell s Msg → Node) : World s X Msg :=
    ⟨g, salt, fun c => v (.inl (.inr c)), seed, fun c => v (.inl (.inl c)), fun c => v (.inr (.inl c)), fun c => v (.inr (.inr c))⟩
  have val (g v) : (w g v).val = v := by funext c; rcases c with (c | c) | c | c <;> rfl
  let P (g : X → Node) : Cell s Msg → X := let H p := g (e p); let pk := keyI s H seed salt; e ∘ fun
    | .inl (.inl c) => .secret seed (addr s c.1 c.2)
    | .inl (.inr c) => .leaf salt (addr s c.1 c.2) (secretI s H seed c.1 c.2)
    | .inr (.inl c) => .index pk c.1 c.2 (if s.hides then before (metI s H seed pk c.2) c.1 else 0)
    | .inr (.inr m) => .output pk m (metI s H seed pk m)
  have hash (g v) : extend (e ∘ (w g v).pt e) v g = (w g v).hash e := by rw [World.hash, val]
  rw [mean_program (fun g v => e ∘ (w g v).pt e) P (fun g v => e.injective.comp (World.pt_inj ..)) fun g v => ?_]
  · congr 1; funext g
    rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow ..).symm, mean_unif_prod,
      ← mean_unif_congr (Equiv.sumArrowEquivProdArrow (Pos s) (Pos s) Node).symm, mean_unif_prod, mean_comm]
    congr 1; funext L; congr 1; funext S
    rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow ..).symm, mean_unif_prod]
    simp only [hash]; rfl
  · have k := (w g v).key_eq e; have x := (w g v).met_eq e; have y := (w g v).secret_eq e
    rw [hash]; funext c
    rcases c with (c | c) | c | c
    · rfl
    · exact congrArg (fun z => e (.leaf _ _ z)) (y ..)
    all_goals simp only [P, World.pt, comp]; rw [show keyI s _ seed salt = _ from k, show metI s _ seed _ _ = _ from x _]
end Vrf.Hash.Walk
