import MaskedHiding.InnerLoopBound
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {τ An Ω Ω' β Msg : Type}

theorem zsplit_le [DecidableEq β] (μ : Law Ω) (μ' : Law Ω') (v : Ω → β) (v' : Ω' → β) (H : β → Ω → ℝ) (H' : β → Ω' → ℝ)
    (h : ∀ b, (μ.E fun ω => if v ω = b then H b ω else 0) ≤ μ'.E fun ω => if v' ω = b then H' b ω else 0) :
    (μ.E fun ω => H (v ω) ω) ≤ μ'.E fun ω => H' (v' ω) ω := by
  set s := μ.w.support.image v ∪ μ'.w.support.image v'
  have a : (μ.E fun ω => H (v ω) ω) = ∑ b ∈ s, μ.E fun ω => if v ω = b then H b ω else 0 := by
    rw [← E_sum]; refine E_congr' _ fun ω hω => ?_
    rw [sum_ite_eq, if_pos (mem_union_left _ (mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hω)))]
  have a' : (μ'.E fun ω => H' (v' ω) ω) = ∑ b ∈ s, μ'.E fun ω => if v' ω = b then H' b ω else 0 := by
    rw [← E_sum]; refine E_congr' _ fun ω hω => ?_
    rw [sum_ite_eq, if_pos (mem_union_right _ (mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hω)))]
  rw [a, a']; exact sum_le_sum fun b _ => h b

theorem trace_le (μ : Law Ω) (μ' : Law Ω') (vs : Ω → List An → List Msg) (vs' : Ω' → List An → List Msg)
    (hv : ∀ ω a as, (vs ω (a :: as)).tail = vs ω as) (hv' : ∀ ω a as, (vs' ω (a :: as)).tail = vs' ω as)
    (F : τ → List Msg → List An → τ × Option An) (ok Inv : List An → Prop) (n : ℕ)
    (hI : ∀ t b as a, Inv as → (F t b as).2 = some a → ok (a :: as) → Inv (a :: as))
    (h : ∀ as, Inv as → as.length ≤ n → ∀ G : List Msg → ℝ,
      (μ.E fun ω => G (vs ω as)) = μ'.E fun ω => G (vs' ω as)) :
    ∀ k t as (Φ : List Msg → τ × List An × Option An → List Msg → ℝ), Inv as → as.length + k = n →
      (μ.E fun ω => Φ (vs ω as) (loop (fun t as => F t (vs ω as) as) ok k t as)
        (vs ω (loop (fun t as => F t (vs ω as) as) ok k t as).2.1)) ≤
      μ'.E fun ω => Φ (vs' ω as) (loop (fun t as => F t (vs' ω as) as) ok k t as)
        (vs' ω (loop (fun t as => F t (vs' ω as) as) ok k t as).2.1) := by
  intro k
  induction k with
  | zero => intro t as Φ hi hk; exact (h as hi (by omega) fun l => Φ l (t, as, none) l).le
  | succ k ih =>
    intro t as Φ hi hk
    refine zsplit_le μ μ' (fun ω => vs ω as) (fun ω => vs' ω as)
      (fun b ω => (fun r => Φ b r (vs ω r.2.1)) ((F t b as).2.elim ((F t b as).1, as, none) fun a =>
        if ok (a :: as) then loop (fun t as => F t (vs ω as) as) ok k (F t b as).1 (a :: as)
        else ((F t b as).1, as, some a)))
      (fun b ω => (fun r => Φ b r (vs' ω r.2.1)) ((F t b as).2.elim ((F t b as).1, as, none) fun a =>
        if ok (a :: as) then loop (fun t as => F t (vs' ω as) as) ok k (F t b as).1 (a :: as)
        else ((F t b as).1, as, some a))) fun b => ?_
    rcases e : (F t b as).2 with _ | a
    · exact (h as hi (by omega) fun l => if l = b then Φ b ((F t b as).1, as, none) l else 0).le
    · simp only [Option.elim_some]
      by_cases c : ok (a :: as)
      · simp only [if_pos c]
        have := ih (F t b as).1 (a :: as) (fun l r m => if l.tail = b then Φ b r m else 0)
          (hI t b as a hi e c) (by simp; omega)
        simpa only [hv, hv'] using this
      · simp only [if_neg c]
        exact (h as hi (by omega) fun l => if l = b then Φ b ((F t b as).1, as, some a) l else 0).le

theorem mass_le (μ : Law Ω) (vs : Ω → List An → List Msg)
    (hv : ∀ ω a as, (vs ω (a :: as)).tail = vs ω as)
    (F : τ → List Msg → List An → τ × Option An) (ok Inv : List An → Prop)
    (hI : ∀ t b as a, Inv as → (F t b as).2 = some a → ok (a :: as) → Inv (a :: as))
    (ψ : List Msg → List An → ℝ) (i n : ℕ) (hψ : ∀ l as, as.length ≠ i → ψ l as = 0) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ as b, Inv as → as.length = i → as.length ≤ n →
      (μ.E fun ω => if (vs ω as).tail = b then ψ (vs ω as) as else 0)
        ≤ μ.E fun ω => if (vs ω as).tail = b then ε else 0) :
    ∀ k t as b, Inv as → as.length ≤ i → as.length + k = n →
      (μ.E fun ω => if (vs ω as).tail = b then
        acc (fun t as => F t (vs ω as) as) ok (fun as => ψ (vs ω as) as) k t as else 0)
        ≤ μ.E fun ω => if (vs ω as).tail = b then ε else 0 := by
  intro k
  induction k with
  | zero => intro t as b _ _ _; exact E_mono _ fun ω => by simp only [acc]; split_ifs <;> simp [h0]
  | succ k ih =>
    intro t as b hi hk hn
    by_cases c : as.length = i
    · refine le_trans (le_of_eq (E_congr _ fun ω => ?_)) (h as b hi c (by omega))
      simp only [acc]
      rcases (F t (vs ω as) as).2 with _ | a
      · simp
      · simp [acc_late (fun t as => F t (vs ω as) as) ok (fun as => hψ (vs ω as) as) k _ (a :: as)
          (by simp; omega)]
    · simp only [acc, hψ _ as c, zero_add]
      refine zsplit_le μ μ (fun ω => vs ω as) (fun ω => vs ω as)
        (fun l ω => if l.tail = b then (F t l as).2.elim 0 fun a => if ok (a :: as) then
          acc (fun t as => F t (vs ω as) as) ok (fun as => ψ (vs ω as) as) k (F t l as).1 (a :: as) else 0
          else 0) (fun l ω => if l.tail = b then ε else 0) fun l => ?_
      by_cases c1 : l.tail = b
      · simp only [if_pos c1]
        rcases e : (F t l as).2 with _ | a
        · exact E_mono _ fun ω => by split_ifs <;> simp [h0]
        · simp only [Option.elim_some]
          by_cases c2 : ok (a :: as)
          · simp only [if_pos c2]
            have := ih (F t l as).1 (a :: as) l (hI t l as a hi e c2) (by simp; omega) (by simp; omega)
            simpa only [hv] using this
          · simp only [if_neg c2]
            exact E_mono _ fun ω => by split_ifs <;> simp [h0]
      · simp only [if_neg c1]; exact le_rfl

theorem first_spec {Nn : Type} [LinearOrder Nn] {p : Nn → Prop} {ν : Nn} (h : first p = some ν) : p ν := by
  unfold first at h; split_ifs at h with e
  obtain rfl := Option.some.inj h; exact e.choose_spec.1

section Adjust
variable {Nn Val Sn : Type} [LinearOrder Nn] (cap : Nn → Prop) (ps : Val → Prop)
def patch (y : Val) (l : Nn → Val) : Nn → Val :=
  vw ((first fun ν => cap ν ∧ ps (l ν)).map fun ν => (ν, y)) l

theorem first_patch {y : Val} (hy : ps y) (l : Nn → Val) :
    (first fun ν => cap ν ∧ ps (patch cap ps y l ν)) = first fun ν => cap ν ∧ ps (l ν) := by
  congr 1; funext ν
  unfold patch
  rcases e : (first fun ν => cap ν ∧ ps (l ν)) with _ | ν0
  · rfl
  · by_cases c : ν = ν0
    · subst c; simp [vw, hy, (first_spec e).2]
    · simp [vw, c]

def oldv (y : {y // ps y}) (l : Nn → Val) : {y // ps y} :=
  ⟨(first fun ν => cap ν ∧ ps (l ν)).elim y.1 l, by
    rcases e : (first fun ν => cap ν ∧ ps (l ν)) with _ | ν0
    · exact y.2
    · exact (first_spec e).2⟩

/-- a fresh line with its first passing entry replaced is uniform -/
theorem E_patch [Finite Nn] [Finite Val] [Nonempty Val] [Finite Sn] [Nonempty {y // ps y}] (c : Sn)
    (F : (Sn → Nn → Val) → ℝ) :
    ((unif {y // ps y}).E fun y => (unif (Sn → Nn → Val)).E fun ρ =>
      F (Function.update ρ c (patch cap ps y (ρ c)))) = (unif (Sn → Nn → Val)).E F := by
  have e : Function.Injective fun p : {y // ps y} × (Sn → Nn → Val) =>
      (oldv cap ps p.1 (p.2 c), Function.update p.2 c (patch cap ps p.1 (p.2 c))) := by
    refine Function.LeftInverse.injective (g := fun p : {y // ps y} × (Sn → Nn → Val) =>
      (oldv cap ps p.1 (p.2 c), Function.update p.2 c (patch cap ps p.1 (p.2 c)))) ?_
    rintro ⟨y, ρ⟩
    simp only [Function.update_self, Function.update_idem]
    have k := first_patch cap ps y.2 (ρ c)
    have k1 : oldv cap ps (oldv cap ps y (ρ c)) (patch cap ps y (ρ c)) = y := by
      apply Subtype.ext
      simp only [oldv, k]
      unfold patch
      rcases (first fun ν => cap ν ∧ ps (ρ c ν)) with _ | ν0 <;> simp [vw]
    have k2 : patch cap ps (oldv cap ps y (ρ c)) (patch cap ps y (ρ c)) = ρ c := by
      conv_lhs => rw [patch, k]
      simp only [oldv]
      unfold patch
      rcases (first fun ν => cap ν ∧ ps (ρ c ν)) with _ | ν0 <;> simp [vw]
    rw [k1, k2, Function.update_eq_self]
  have := E_unif_inj e (fun p => F p.2)
  rw [E_unif_prod, E_unif_prod] at this
  simpa using this
end Adjust
end MaskedHiding
