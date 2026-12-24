import RedrawFloors.TreeSchemeStatement
import RedrawFloors.LateRedrawForger
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Tree

section rd
variable {X Y α ι : Type} (ad : ι → X) (k : (ι → Y) → Q X Y α)
lemma rdL_run (f : X → Y) : ∀ (l : List ι) (acc : ι → Y),
    (rdL ad k l acc).run f = (k fun i => if i ∈ l then f (ad i) else acc i).run f ∧
    (rdL ad k l acc).calls f = l.map ad ++ (k fun i => if i ∈ l then f (ad i) else acc i).calls f
  | [], acc => by simp [rdL]
  | j :: l, acc => by
      have e : (fun i => if i ∈ l then f (ad i) else Function.update acc j (f (ad j)) i)
          = fun i => if i ∈ j :: l then f (ad i) else acc i := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      have := rdL_run f l (Function.update acc j (f (ad j)))
      rw [e] at this
      simp only [rdL, Q.run, Q.calls, this, List.map_cons, List.cons_append, and_self]
lemma rdL_depth {n : ℕ} (hk : ∀ y, (k y).Depth n) : ∀ (l : List ι) (acc : ι → Y),
    (rdL ad k l acc).Depth (l.length + n)
  | [], acc => by simpa [rdL] using hk acc
  | j :: l, acc => ⟨by simp; omega, fun y => (rdL_depth hk l _).mono (by simp)⟩
variable [Fintype ι] [Nonempty Y]
lemma rd_run (f : X → Y) : (rd ad k).run f = (k fun i => f (ad i)).run f := by
  simpa [rd] using (rdL_run ad k f univ.toList _).1
lemma rd_calls (f : X → Y) (x : X) :
    x ∈ (rd ad k).calls f ↔ (∃ i, ad i = x) ∨ x ∈ (k fun i => f (ad i)).calls f := by
  rw [rd, (rdL_run ad k f univ.toList _).2]; simp
lemma rd_depth {n : ℕ} (hk : ∀ y, (k y).Depth n) : (rd ad k).Depth (Fintype.card ι + n) := by
  simpa [rd] using rdL_depth ad k hk univ.toList _
end rd

section unif
variable {ι κ Y : Type} [Fintype ι] [Fintype κ] [Fintype Y] [Nonempty Y]
abbrev U (ι Y : Type) [Fintype ι] [Fintype Y] [Nonempty Y] : Law (ι → Y) := Law.pi fun _ => Law.unif Y
lemma U_inj (T : (ι → Y) → ι → Y) (hT : Function.Injective T) (G : (ι → Y) → ℝ) :
    (U ι Y).E G = (U ι Y).E fun ω => G (T ω) :=
  (Fintype.sum_bijective T (Finite.injective_iff_bijective.1 hT) _ _ fun _ => rfl).symm
lemma U_ext (e : κ → ι) (he : Function.Injective e) (G : (ι → Y) → ℝ) :
    (U ι Y).E G = (U κ Y).E fun f => (U ι Y).E fun ω => G (Function.extend e f ω) := by
  have h1 : (U ι Y).E G = ((U κ Y).prod (U ι Y)).E fun p => G p.2 := by rw [Law.E_prod]; simp
  rw [h1, ← Law.E_prod (U κ Y) (U ι Y) fun p => G (Function.extend e p.1 p.2)]
  symm
  refine Fintype.sum_bijective (fun p : (κ → Y) × (ι → Y) => (p.2 ∘ e, Function.extend e p.1 p.2))
    (Function.Involutive.bijective fun p => ?_) _ _ fun p => rfl
  ext i
  · simp [he.extend_apply]
  · by_cases h : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := h; simp [he.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
lemma unif_eq (y0 : Y) : ((Law.unif Y).E fun y => ind (y = y0)) = 1 / Fintype.card Y := by
  simp [Law.E, Law.unif, ind]
end unif

inductive Ix (L : ℕ) (B K Y M : Type)
  | z
  | sec (u : Node L B) (p : Pos B K)
  | img (u : Node L B) (p : Pos B K)
  | dig (u : Node L B)
  | R (m : M)
  | ix (m : M)
  | dm (m : M)
  | g (x : Addr L B K Y M)

variable {L : ℕ} {B K Y M : Type} [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M]
set_option synthInstance.maxSize 2000 in
instance : Fintype (Ix L B K Y M) := derive_fintype% _

abbrev Wd (L : ℕ) (B K Y M : Type) := Ix L B K Y M → Y
variable (rI : Y → Fin L → B) (rD : Y → K → B)

def pkH (ω : Wd L B K Y M) (u : Node L B) : Pos B K → Y := fun p => ω (.img u p)
/-- where the value of a cell comes from -/
def src (ω : Wd L B K Y M) : Addr L B K Y M → Ix L B K Y M
  | .c0 z u p => if z = ω .z then .sec u p else .g (.c0 z u p)
  | .c1 u p x => if x = ω (.sec u p) then .img u p else .g (.c1 u p x)
  | .c2 u pk => if pk = pkH ω u then .dig u else .g (.c2 u pk)
  | .c3 z m => if z = ω .z then .R m else .g (.c3 z m)
  | .c4 R idx m => if R = ω (.R m) ∧ idx = rI (ω (.ix m)) then .dm m else .g (.c4 R idx m)
  | .c5 z m => if z = ω .z then .ix m else .g (.c5 z m)
def prog (ω : Wd L B K Y M) (x : Addr L B K Y M) : Y := ω (src rI ω x)
def sw (ω : Wd L B K Y M) : Ix L B K Y M → Ix L B K Y M
  | .z => .z
  | .sec u p => .g (.c0 (ω .z) u p)
  | .img u p => .g (.c1 u p (ω (.sec u p)))
  | .dig u => .g (.c2 u (pkH ω u))
  | .R m => .g (.c3 (ω .z) m)
  | .ix m => .g (.c5 (ω .z) m)
  | .dm m => .g (.c4 (ω (.R m)) (rI (ω (.ix m))) m)
  | .g x => src rI ω x

lemma sw_sw (ω : Wd L B K Y M) (i) : sw rI ω (sw rI ω i) = i := by
  cases i with
  | g x => cases x <;> simp only [sw, src] <;> split_ifs with h <;> simp [sw, src, h]
  | _ => simp [sw, src]

lemma sw_inj : Function.Injective fun (ω : Wd L B K Y M) i => ω (sw rI ω i) := by
  intro a b h
  have h' : ∀ i, a (sw rI a i) = b (sw rI b i) := congrFun h
  have hz : a .z = b .z := h' .z
  have h0 : ∀ u p, a (.sec u p) = b (.sec u p) := fun u p => by
    simpa [sw, src, hz] using h' (.g (.c0 (b .z) u p))
  have h3 : ∀ m, a (.R m) = b (.R m) := fun m => by simpa [sw, src, hz] using h' (.g (.c3 (b .z) m))
  have h5 : ∀ m, a (.ix m) = b (.ix m) := fun m => by simpa [sw, src, hz] using h' (.g (.c5 (b .z) m))
  have h1 : pkH a = pkH b := by
    funext u p
    simpa [sw, src, h0, pkH] using h' (.g (.c1 u p (b (.sec u p))))
  have hs : sw rI a = sw rI b := by
    funext i
    cases i with
    | g x => cases x <;> simp only [sw, src, hz, h0, h3, h5, h1]
    | _ => simp only [sw, hz, h0, h3, h5, h1]
  funext i
  have := h' (sw rI a i)
  rwa [← hs, sw_sw] at this

lemma reparam (F : Y → (Addr L B K Y M → Y) → ℝ) :
    ((Law.unif Y).E fun z => (U (Addr L B K Y M) Y).E fun f => F z f)
      = (U (Ix L B K Y M) Y).E fun ω => F (ω .z) (prog rI ω) := by
  have e1 := U_inj _ (sw_inj (K := K) (M := M) rI) fun ω => F (ω .z) fun x => ω (.g x)
  refine Eq.trans ?_ e1
  have hg : Function.Injective (Ix.g : Addr L B K Y M → _) := fun _ _ h => by injection h
  rw [U_ext _ hg, Law.E_comm]
  congr 1; funext f
  simp only [hg.extend_apply]
  have : ∀ ω : Wd L B K Y M, Function.extend Ix.g f ω .z = ω .z := fun ω =>
    Function.extend_apply' _ _ _ (by simp)
  simp only [this]
  rw [pi_update _ Ix.z]; simp

def IH (ω : Wd L B K Y M) (m : M) : Fin L → B := rI (ω (.ix m))
def dH (ω : Wd L B K Y M) (m : M) (j : Fin L) : K → B :=
  rD (if (j : ℕ) + 1 < L then ω (.dig (pre (j + 1) (IH rI ω m))) else ω (.dm m))
def sigH (ω : Wd L B K Y M) (m : M) : Sig L B K Y :=
  ⟨ω (.R m), IH rI ω m, dH rI rD ω m, fun j => pkH ω (pre j (IH rI ω m)),
    fun j g => ω (.sec (pre j (IH rI ω m)) (IH rI ω m j, g, dH rI rD ω m j g))⟩

lemma gen_run (z : Y) (f : Addr L B K Y M → Y) : ((TREE M rI rD).Gen z).run f
    = (z, fun p => f (.c1 (fun _ => none) p (f (.c0 z (fun _ => none) p)))) := by
  simp only [TREE, rd_run, Q.run]

lemma p0 (ω : Wd L B K Y M) (u p) : prog rI ω (.c0 (ω .z) u p) = ω (.sec u p) := by simp [prog, src]
lemma p1 (ω : Wd L B K Y M) (u p) : prog rI ω (.c1 u p (ω (.sec u p))) = pkH ω u p := by
  simp [prog, src, pkH]
lemma p3 (ω : Wd L B K Y M) (m) : prog rI ω (.c3 (ω .z) m) = ω (.R m) := by simp [prog, src]
lemma p5 (ω : Wd L B K Y M) (m) : prog rI ω (.c5 (ω .z) m) = ω (.ix m) := by simp [prog, src]

lemma sign_run (ω : Wd L B K Y M) (m : M) (r) :
    ((TREE M rI rD).Sign (ω .z) m r).run (prog rI ω) = sigH rI rD ω m := by
  have : ∀ j, rD (prog rI ω (dcell m (ω (.R m)) (rI (ω (.ix m)))
      (fun j p => pkH ω (pre j (rI (ω (.ix m)))) p) j)) = dH rI rD ω m j := fun j => by
    unfold dcell dH
    split_ifs <;> simp [prog, src, IH]
  simp only [TREE, rd_run, Q.run, p0, p1, p3, p5, this]
  rfl

lemma sign_calls (ω : Wd L B K Y M) (m : M) (r) (x) :
    x ∈ ((TREE M rI rD).Sign (ω .z) m r).calls (prog rI ω) ↔ x = .c3 (ω .z) m ∨ x = .c5 (ω .z) m ∨
      (∃ a : Fin L × Pos B K, .c0 (ω .z) (pre a.1 (IH rI ω m)) a.2 = x) ∨
      (∃ a : Fin L × Pos B K, .c1 (pre a.1 (IH rI ω m)) a.2 (ω (.sec (pre a.1 (IH rI ω m)) a.2)) = x) ∨
      ∃ j, dcell m (ω (.R m)) (IH rI ω m) (fun j => pkH ω (pre j (IH rI ω m))) j = x := by
  simp only [TREE, rd_calls, Q.calls, p0, p1, p3, p5, List.mem_cons, List.not_mem_nil, or_false]
  rfl

lemma gen_calls (ω : Wd L B K Y M) (x) :
    x ∈ ((TREE M rI rD).Gen (ω .z)).calls (prog rI ω) ↔ (∃ p, .c0 (ω .z) (fun _ => none) p = x) ∨
      ∃ p, .c1 (fun _ => none) p (ω (.sec (fun _ => none) p)) = x := by
  simp only [TREE, rd_calls, Q.calls, p0, List.not_mem_nil, or_false]

lemma ver_run (pk m s) (f : Addr L B K Y M → Y) : ((TREE M rI rD).Ver pk m s).run f = true ↔
    ∀ j, rD (f (vcell m s (j, none))) = s.d j ∧
      ∀ g, f (vcell m s (j, some g)) = (if (j : ℕ) = 0 then pk else s.p j) (s.idx j, g, s.d j g) := by
  simp only [TREE, rd_run, Q.run, decide_eq_true_eq]

lemma pre_zero (idx : Fin L → B) : pre 0 idx = fun _ => none := by funext i; simp [pre]

variable [Nonempty M]
lemma bounds : (TREE M rI rD).Bounds (2 * Fintype.card K * Fintype.card B ^ 2)
    (L * (2 * Fintype.card K * Fintype.card B ^ 2 + 1) + 2) (L * (Fintype.card K + 1)) where
  gen z := Q.Depth.mono (rd_depth _ _ fun _ => rd_depth _ _ (n := 0) fun _ => by exact trivial)
    (by simp only [Fintype.card_prod]; exact le_of_eq (by ring))
  sign z m r := ⟨by omega, fun _ => ⟨by omega, fun _ =>
    Q.Depth.mono (rd_depth _ _ fun _ => rd_depth _ _ fun _ => rd_depth _ _ (n := 0) fun _ => by exact trivial)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Nat.add_succ_sub_one, Nat.add_sub_cancel]
        exact le_of_eq (by ring))⟩⟩
  ver pk m s := Q.Depth.mono (rd_depth _ _ (n := 0) fun _ => by exact trivial) (by simp)

lemma detq : (TREE M rI rD).DetQuery := fun k m s f g => by
  ext x; simp only [TREE, List.mem_toFinset, rd_calls, Q.calls]

lemma complete (z f ρ) : (TREE M rI rD).Acc z f ρ f := by
  unfold Scheme.Acc Scheme.verT Scheme.pk Scheme.sk
  rw [ver_run, gen_run]
  intro j
  simp only [TREE, rd_run, Q.run, vcell, true_and]
  intro g
  split_ifs with h
  · simp only [h, pre_zero]
  · rfl

theorem balancedExists : BalancedExists := by
  intro Y D _ _ _ ⟨c, hc⟩
  have e : Y ≃ D × Fin c := Fintype.equivOfCardEq (by simp [hc])
  have h0 : 0 < Fintype.card Y := Fintype.card_pos
  have hc0 : (c : ℝ) ≠ 0 := by rintro h; have : c = 0 := by exact_mod_cast h
                               simp [this] at hc
  refine ⟨fun y => (e y).1, fun d => ?_⟩
  simp only [Law.E, Law.unif, ← mul_sum]
  rw [Fintype.sum_equiv e _ (fun p => ind (p.1 = d)) fun _ => rfl, Fintype.sum_prod_type_right, hc]
  simp [ind]
  field_simp
end Tree
end PlainSigFloors
