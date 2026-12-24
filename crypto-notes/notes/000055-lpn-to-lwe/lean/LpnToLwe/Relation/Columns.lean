import LpnToLwe.Generator.Definition
import LpnToLwe.Relation.Definition
import LpnToLwe.Relation.Stacks

/-!
# The columns are pseudorandom

A column is a pad, minus a mask that depends only on the keys of later passes. So the columns can be replaced by uniform
ones in the order of the passes, once the keys of the first pass, which come from the generator, have been replaced.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {Q : ℕ} [NeZero Q] {ι X Slot : Type} [Fintype ι] [Fintype X] [Fintype Slot] {d b S W space time : ℕ} {ε p : ℝ}

/-- Pads stay pseudorandom if each is shifted by a vector that depends on the family and on the keys of later pads. -/
theorem Pad.Secure.chain {pad : Pad Q ι d b} (h : pad.Secure S ε) (rank : X → ℕ)
    (shift : (X → Fin d → Str b) → X → (Fin d → Str b → ι → ZMod Q) → ι → ZMod Q)
    (affine : ∀ keys x, Affine (shift keys x))
    (later : ∀ x, DependsOn (shift · x) {x' | rank x < rank x'}) :
    (pad.family.bind fun P => (unif (X → Fin d → Str b)).bind fun keys => (pad.noise.iid X).map fun e x =>
      ∑ l, P l (keys x l) + e x - shift keys x P) ≋[S, Fintype.card X * ε] unif _ := by
  classical
  let Coin := ((Fin d → Str b) × (ι → ZMod Q)) × (ι → ZMod Q)
  let coin : Law Coin := ((unif _).prod pad.noise).prod (unif _)
  let mixed (s : Finset X) (P : Fin d → Str b → ι → ZMod Q) (ω : X → Coin) (x : X) :=
    if x ∈ s then ∑ l, P l ((ω x).1.1 l) + (ω x).1.2 - shift (fun x => (ω x).1.1) x P else (ω x).2
  suffices ∀ s : Finset X, (pad.family.bind fun P => (coin.iid X).map (mixed s P)) ≋[S, #s * ε] unif _ from
    (this univ).congr (by ext; simp [coin, Coin, mixed, Law.iid, Law.pi_prod, Law.ex_prod, unif_fun X]) rfl
  intro s
  refine Finset.induction_on_min_value rank s ?_ fun a s new first ih => ?_
  · exact (AffIndist.of_eq (by ext; simp [coin, Coin, mixed, Law.iid, Law.pi_prod, Law.ex_prod, unif_fun X])).le
      (by simp)
  rw [card_insert_of_notMem new]
  refine (AffIndist.trans (ε := ε) ?_ ih).le (by push_cast; linarith)
  -- The key of `a` occurs in no column that has not been replaced, except in its own pad.
  have unused (ω : X → Coin) (c x) (le : rank a ≤ rank x) :
      shift (fun x => (Function.update ω a c x).1.1) x = shift (fun x => (ω x).1.1) x :=
    later x fun x' (lt : rank x < rank x') => by rw [Function.update_of_ne (by rintro rfl; omega)]
  have plant (P ω c) (t : Finset X) (same : ∀ x ≠ a, x ∈ t ↔ x ∈ s) : mixed t P (Function.update ω a c) = fun x =>
      if x = a then (if a ∈ t then ∑ l, P l (c.1.1 l) + c.1.2 - shift (fun x => (ω x).1.1) a P else c.2)
      else mixed s P ω x := funext fun x => by
    obtain rfl | ne := eq_or_ne x a
    · simp only [mixed, Function.update_self, ite_true, unused ω c x le_rfl]
    by_cases hx : x ∈ s
    · simp only [mixed, same x ne, hx, ne, ite_true, ite_false, Function.update_of_ne ne, unused ω c x (first x hx)]
    · simp only [mixed, same x ne, hx, ne, ite_false, Function.update_of_ne ne]
  refine (AffIndist.reduce h (coin.iid X)
    (fun ω q x => if x = a then q.2 - shift (fun x => (ω x).1.1) a q.1 else mixed s q.1 ω x) fun ω => .pi fun x =>
      .ite _ (Affine.id.snd.sub ((affine _ a).comp Affine.id.fst))
        (.ite _ (.sub (by fun_prop) ((affine _ x).comp Affine.id.fst)) (.const _))).congr ?_ ?_ <;> ext φ <;>
    simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm pad.noise (coin.iid X),
      Law.ex_comm (unif _) (coin.iid X)] <;>
    refine pad.family.ex_congr fun P => .trans (Law.ex_congr _ fun ω => ?_) (Law.ex_pi_update (fun _ => coin) a _).symm
  · simp only [plant P ω _ (insert a s) (by simp +contextual), mem_insert_self, ite_true, coin, Coin, Law.ex_prod,
      Law.ex_const]
  · simp only [plant P ω _ s (by simp), new, ite_false, coin, Coin, Law.ex_prod, Law.ex_const]
    exact ex_unif_equiv (Equiv.subRight (shift (fun x => (ω x).1.1) a P)) fun u =>
      φ fun x => if x = a then u else mixed s P ω x

omit [NeZero Q] in
/-- A sparse relation survives rare noise. -/
theorem Relation.Leads.isSumOfColumns {κ Ω : Type} {col : κ → ι → ZMod Q} {z : ι → ZMod Q}
    (h : Relation.Leads col W z 0) (hp : 0 ≤ p) (noise : Law Ω) (e : Ω → κ → ι → ZMod Q)
    (rare : ∀ c r, noise.pr (e · c r ≠ 0) ≤ p) :
    1 - Fintype.card ι * W * p ≤ noise.pr fun ω => IsSumOfColumns W (of fun r c => col c r + e ω c r, z) := by
  obtain ⟨pick, total⟩ := mem_nsmul_insert_zero_range.1 h
  have noisy := noise.pr_exists_le_card_mul_const (p := p)
    (E := fun (i : ι × Fin W) ω => (pick i.2).elim 0 (e ω) i.1 ≠ 0) fun i => by
      cases pick i.2
      exacts [(noise.pr_eq_zero fun _ h => h rfl).trans_le hp, rare _ _]
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at noisy
  refine (sub_le_sub_left noisy 1).trans ((noise.pr_not _).ge.trans (noise.pr_mono fun ω quiet => ?_))
  refine mem_nsmul_insert_zero_range.2 ⟨pick, .trans (sum_congr rfl fun i _ => funext fun r => ?_) (sub_zero z ▸ total)⟩
  have clean : (pick i).elim 0 (e ω) r = 0 := not_not.1 (not_exists.1 quiet (r, i))
  generalize pick i = c at clean
  cases c
  exacts [rfl, add_eq_left.2 clean]

/-! ## The matrix -/

namespace Relation
variable {Pub : Type} (rank : X → ℕ)
  (out : (Pub → F2) → (X → Fin d → Str b) → (Slot → Fin d × Str b → ι → ZMod Q) → (ι → ZMod Q) → X × Slot → ι → ZMod Q)

/-- One family of long vectors is cut into a family of masks for each slot. -/
def cut (P : Fin d → Str b → Slot × ι → ZMod Q) (s : Slot) (a : Fin d × Str b) (r : ι) : ZMod Q := P a.1 a.2 (s, r)

/-- The matrix and the vector `z`. There is a column for each key and each slot: the part of the pad with that key which
lies in that slot, minus a mask `out`. -/
def matrix (z : ι → ZMod Q) (P : Fin d → Str b → Slot × ι → ZMod Q) (e : X → Slot × ι → ZMod Q) (pub : Pub → F2)
    (keys : X → Fin d → Str b) : Matrix ι (X × Slot) (ZMod Q) × (ι → ZMod Q) :=
  (of fun r c => (∑ l, cut P c.2 (l, keys c.1 l) - out pub keys (cut P) z c) r + e c.1 (c.2, r), z)

/-- The mask `out` of a column depends only on the keys of higher rank than the column's own. -/
def UsesLaterKeys : Prop := ∀ pub mask z c, DependsOn (out pub · mask z c) {x | rank c.1 < rank x}

/-- The keys of rank 0 are taken from `first`, and the others from `rest`. -/
def splice (first : X × Fin d → Str b) (rest : X → Fin d → Str b) (x : X) : Fin d → Str b :=
  if rank x = 0 then fun l => first (x, l) else rest x

theorem law_splice : (law fun q : (X → Fin d → Str b) × (X × Fin d → Str b) => splice rank q.2 q.1) = unif _ :=
  law_of_surjective (Ω := (X → Fin d → Str b) × (X × Fin d → Str b))
    (.mk' (fun q => splice rank q.2 q.1) fun _ _ => funext fun x => by
      by_cases h : rank x = 0 <;> simp [splice, h, Pi.add_def])
    fun keys => ⟨(keys, fun i => keys i.1 i.2), funext fun x => ite_self _⟩

variable {rank out}

/-- With uniform keys, the columns can be replaced by uniform ones in the order of their ranks. -/
theorem matrix_pseudorandom {pad : Pad Q (Slot × ι) d b} (secure : pad.Secure S ε) (later : UsesLaterKeys rank out)
    (affine : ∀ pub keys z c, Affine (out pub keys · z c)) (pub : Pub → F2) :
    ((unif _).bind fun z => pad.family.bind fun P => (unif _).bind fun keys => (pad.noise.iid X).map fun e =>
      matrix out z P e pub keys) ≋[S, Fintype.card X * ε] unif _ := by
  let columns : (X → Slot × ι → ZMod Q) ≃ Matrix ι (X × Slot) (ZMod Q) :=
    ⟨fun v r c => v c.1 (c.2, r), fun A x i => A i.2 (x, i.1), fun _ => rfl, fun _ => rfl⟩
  have chain (z) := secure.chain rank (fun keys x P i => out pub keys (cut P) z (x, i.1) i.2)
    (fun keys x => .pi fun i => (Affine.apply i.2).comp ((affine pub keys z (x, i.1)).comp (f := cut) fun _ _ _ => rfl))
    fun x _ _ same => funext₂ fun P i => congrFun (later _ _ _ (x, i.1) same) i.2
  refine (AffIndist.bind (unif (ι → ZMod Q)) fun z =>
    (chain z).map (fun v => (columns v, z)) (.prodMk (fun _ _ _ => rfl) (.const z))).congr ?_ ?_
  · ext φ
    simp only [Law.ex_bind, Law.ex_map]
    iterate 4 refine Law.ex_congr _ fun _ => ?_
    exact congrArg φ (Prod.ext (Matrix.ext fun r c => (add_sub_right_comm _ _ _).trans (by simp [matrix, cut])) rfl)
  · rw [← law_id (Ω := Matrix ι (X × Slot) (ZMod Q) × _), law_prod']
    exact Law.bind_congr _ fun z => law_equiv columns (·, z)

end Relation

open Relation
variable {rank : X → ℕ} {G : Generator (X × Fin d) b space time}
  {out : (G.Pub → F2) → (X → Fin d → Str b) → (Slot → Fin d × Str b → ι → ZMod Q) → (ι → ZMod Q) →
    X × Slot → ι → ZMod Q}

omit [NeZero Q] in
/-- The matrix is computed from the output of the generator, without its seed. So that output can be replaced. -/
theorem Generator.Secure.replace_first (pseudorandom : G.Secure S ε) (later : UsesLaterKeys rank out)
    (isPublic : ∀ keys mask z c, (out · keys mask z c) ∈ affineIn (Set.range fun i (pub : G.Pub → F2) => pub i) _)
    (z P rest e) : (G.law.map fun y => matrix out z P e y.1 (splice rank (G.out y) rest)) ≋[S, ε]
      G.law.bind fun y => _root_.law fun u => matrix out z P e y.1 (splice rank u rest) := by
  classical
  let table (i : X × Fin d) (v : Str b) : Matrix ι (X × Slot) (ZMod Q) × (ι → ZMod Q) :=
    (of fun r c => if i.1 = c.1 then (if rank c.1 = 0 then P i.2 v (c.2, r) - P i.2 (rest c.1 i.2) (c.2, r) else 0)
      else 0, 0)
  have split (pub u) :
      matrix out z P e pub (splice rank u rest) = matrix out z P e pub rest + ∑ i, table i (u i) := by
    refine Prod.ext (Matrix.ext fun r c => ?_) (by simp [matrix, table, Prod.snd_sum])
    have same : out pub (splice rank u rest) (cut P) z c = out pub rest (cut P) z c :=
      later pub (cut P) z c fun _ lt => ite_eq_right (Nat.ne_zero_of_lt lt)
    simp only [matrix, table, Prod.fst_add, Prod.fst_sum, Matrix.add_apply, Matrix.sum_apply, of_apply, sum_ite_eq',
      same, Fintype.sum_prod_type_right]
    by_cases first : rank c.1 = 0 <;> simp [splice, cut, first]
    ring
  simp only [split]
  refine pseudorandom _ (matrix out z P e · rest) (affineIn.prodMk
    (affineIn.pi (A := fun _ : ι => X × Slot → ZMod Q) fun r => affineIn.pi fun c => ?_) (affineIn.const z)) table
  exact affineIn.map (isPublic rest (cut P) z c)
    (f := fun v => (∑ l, cut P c.2 (l, rest c.1 l)) r - v r + e c.1 (c.2, r)) (by fun_prop)

/-- Suppose that `z` is a sum of few of the columns without their noise whenever the keys of rank 0 are the output of
the generator. Then we have a pseudorandom matrix with a sparse relation. -/
theorem HasRelation.of_cycle {pad : Pad Q (Slot × ι) d b} (secure : pad.Secure S ε) (hp : 0 ≤ p)
    (rare : ∀ i, pad.noise.pr (· i ≠ 0) ≤ p) (pseudorandom : G.Secure S ε) (later : UsesLaterKeys rank out)
    (affine : ∀ pub keys z c, Affine (out pub keys · z c))
    (isPublic : ∀ keys mask z c, (out · keys mask z c) ∈ affineIn (Set.range fun i (pub : G.Pub → F2) => pub i) _)
    (cycle : ∀ y keys mask z, (∀ x, rank x = 0 → ∀ l, keys x l = G.out y (x, l)) →
      Leads (fun c => ∑ l, mask c.2 (l, keys c.1 l) - out y.1 keys mask z c) W z 0) :
    HasRelation Q ι S (ε + Fintype.card X * ε) (Fintype.card (X × Slot)) W (Fintype.card ι * W * p) := by
  let advice := (unif (ι → ZMod Q)).prod (pad.family.prod ((unif (X → Fin d → Str b)).prod (pad.noise.iid X)))
  have generator := AffIndist.bind advice fun a => pseudorandom.replace_first later isPublic a.1 a.2.1 a.2.2.1 a.2.2.2
  have pads := AffIndist.bind G.law fun y => matrix_pseudorandom secure later affine y.1
  refine ⟨X × Slot, inferInstance, _, le_rfl, generator.trans (pads.congr ?uniformKeys (Law.bind_const _ _)), ?relation⟩
  case uniformKeys =>
    ext φ
    simp only [advice, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, Law.ex_comm _ G.law,
      Law.ex_comm (pad.noise.iid X) (unif _)]
    iterate 3 refine Law.ex_congr _ fun _ => ?_
    rw [← ex_unif_comp (law_splice rank), ex_unif_pair]
  case relation =>
    simp only [advice, Law.prod_bind, Law.map, Law.bind_comm (pad.noise.iid X) G.law]
    simp only [Law.pr_bind]
    refine Law.const_le_ex _ fun z => Law.const_le_ex _ fun P => Law.const_le_ex _ fun rest =>
      Law.const_le_ex _ fun y => ?_
    have leads := cycle y (splice rank (G.out y) rest) (cut P) z fun x first l => by simp [splice, first]
    exact leads.isSumOfColumns hp (pad.noise.iid X) (fun e c r => e c.1 (c.2, r)) fun c r =>
      (Law.pr_pi_apply (fun _ => pad.noise) c.1 (· (c.2, r) ≠ 0)).trans_le (rare _)

end LpnToLwe
