import Vrf.Hash.SelfSalt.Statement.Secrecy
import Vrf.Hash.SelfSalt.Proof.Loads
import Vrf.Hash.Delay.Proof.Base
import Common.Hops.Proof.Table
/-! The honest values form a family: points differ, salts seldom meet, and unknown values are hidden. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core Vrf.Hash.Bias Vrf.Hash.Delay
variable {X Msg : Type} {w n N : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X)

theorem ix_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : ix a = ix b) : a = b := by
  have := congrArg Fin.val h
  simp only [Fin.val_ofNat] at this; omega
omit hw in
theorem place_at (i : Fin n) {s} (h : s < N + 3) : (Name.at N i s).place = s := Nat.mod_eq_of_lt h
omit hw in
theorem at_place {c : Name n N} (h : c.2 ≠ none) : Name.at N c.1 c.place = c := by
  obtain ⟨i, _ | s⟩ := c
  · exact (h rfl).elim
  · simp [Name.at, Name.place]
/-- With the same distinct salts, a point names its value, and the values inside it. -/
theorem point_eq (hN : N + 1 < 2 ^ 32) {v v' : Name n N → Node} (s : ∀ i, v' (i, none) = v (i, none)) (g : (family e n N).good v)
    {c c'} (l : (family e n N).Live c) (l' : (family e n N).Live c') (h : (family e n N).point c v = (family e n N).point c' v') :
    c = c' ∧ ∀ j ∈ (family e n N).ins c, j.2 ≠ none → cw (w := w) (v j) = cw (v' j) := by
  rcases c with c | c <;> rcases c' with c' | c' <;> have h := e.injective h
  · obtain ⟨a, b, x, y⟩ := Point.link.inj h
    have i : c.1 = c'.1 := g (a.trans (by rw [s]))
    have p : c.place = c'.place := by have := ix_inj (by have := l.2; omega) (by have := l'.2; omega) b; omega
    obtain rfl : c = c' := by rw [← at_place l.1, ← at_place l'.1, i, p]
    exact ⟨rfl, by rintro _ (rfl | rfl | rfl) k; exacts [(k rfl).elim, x, y]⟩
  · cases h
  · cases h
  · obtain ⟨a, b, x, y⟩ := Point.output.inj h
    obtain ⟨a, u, v⟩ := Key.mk.inj a
    have i : c.1 = c'.1 := g (a.trans (by rw [s]))
    have p : c.2.1 = c'.2.1 := Fin.ext (by have := ix_inj (by have := c.2.1.2; omega) (by have := c'.2.1.2; omega) b; omega)
    obtain rfl : c = c' := Prod.ext i (Prod.ext p y)
    exact ⟨rfl, by rintro _ (rfl | rfl | rfl | rfl) k; exacts [(k rfl).elim, u, v, x]⟩
theorem coord_le {ι : Type} [Fintype ι] [k : Fintype (ι → Node)] (a : ι) (c : (ι → Node) → Str w) (hc : ∀ s y, c (Function.update s a y) = c s) :
    pr (unif (ι → Node)) (fun v => cw (v a) = c v) ≤ 1 / 256 ^ w := by
  obtain rfl : k = Pi.instFintype := Subsingleton.elim ..
  rw [pr_le_iff (by positivity), ← mean_redraw a]
  refine mean_le _ fun s _ => ?_
  simp only [hc, Function.update_self]
  exact (pr_le_iff (by positivity)).1 (pr_cut_eq _)
omit hw in
theorem salts_rare [Fintype (Name n N → Node)] : pr (unif (Name n N → Node)) (fun v => ¬ Function.Injective fun i => cut 16 (v (i, none))) ≤
    n * (n - 1) / 2 ^ 129 := by
  let S := Finset.univ.sigma fun j : Fin n => Finset.Iio j
  have c : (S.card : ℝ) * 2 = n * (n - 1) := by
    have : S.card * 2 = n * (n - 1) := by
      rw [Finset.card_sigma, ← Finset.sum_range_id_mul_two, ← Fin.sum_univ_eq_sum_range (fun i => i)]; simp
    rcases n with _ | n
    · simp [S]
    · have := congrArg (Nat.cast (R := ℝ)) this
      simpa using this
  refine (Bias.pr_mono _ (E' := fun v => ∃ p ∈ S, cw (w := 16) (v (p.1, none)) = cw (v (p.2, none))) fun v h => ?_).trans
    ((pr_exists S _ _ (c := 1 / 256 ^ 16) fun p hp => coord_le _ _ fun s y => ?_).trans_eq (by rw [← c]; ring))
  · obtain ⟨i, j, a, b⟩ := Function.not_injective_iff.1 h
    rcases lt_or_gt_of_ne b with l | l
    · exact ⟨⟨j, i⟩, by simpa [S] using l, a.symm⟩
    · exact ⟨⟨i, j⟩, by simpa [S] using l, a⟩
  · have : p.2 < p.1 := by simpa [S] using hp
    exact congrArg cw (Hop.Moment.upd_ne (A := fun _ => Node) (by simpa using this.ne))
theorem family_ok (hN : N + 1 < 2 ^ 32) : (family e n N).Ok (n * (n - 1) / 2 ^ 129) (1 / 256 ^ w) where
  nonneg := by positivity
  reads c v v' h := by
    rcases c with c | c
    · simp only [family, val]
      rw [h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))]
    · simp only [family, keyOf, val]
      rw [h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr (.inl rfl))), h _ (.inr (.inr (.inr rfl)))]
  below c h j hj := by
    obtain ⟨i, _ | s⟩ := c
    · exact (h.1 rfl).elim
    have : (s : ℕ) ≤ N := h.2
    rcases hj with rfl | rfl | rfl
    · show 0 < N + 3 - s; omega
    · show N + 3 - (s + 1) % (N + 3) < N + 3 - s; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · show N + 3 - (s + 2) % (N + 3) < N + 3 - s; rw [Nat.mod_eq_of_lt (by omega)]; omega
  apart v c c' g l l' h := (point_eq e hN (fun _ => rfl) g l l' h).1
  rare := @salts_rare n N (_)
  hidden S z x := by
    have salt (u i) : mix ((family e n N).Known S) z u (i, none) = z (i, none) := mix_on (.pub (Nat.zero_le 1))
    by_cases h : ∃ u, let v := mix ((family e n N).Known S) z u
        (family e n N).good v ∧ ∃ c, (family e n N).Live c ∧ ¬ (family e n N).Open S c ∧ (family e n N).point c v = x
    · obtain ⟨u₀, g₀, c₀, l₀, o₀, p₀⟩ := h
      obtain ⟨j, hj, k⟩ : ∃ j ∈ (family e n N).ins c₀, ¬ (family e n N).Known S j := by simpa [Family.Open] using o₀
      have j₂ : j.2 ≠ none := fun a => k (.pub (by show j.place ≤ 1; simp [Name.place, a]))
      refine (Bias.pr_mono _ fun u ⟨_, c, l, _, p⟩ => ?_).trans (@coord_le w _ _ _ (_) j (fun _ => cw (u₀ j)) fun _ _ => rfl)
      have := (point_eq e hN (fun i => by rw [salt, salt]) g₀ l₀ l (p₀.trans p.symm)).2 j hj j₂
      rw [mix_off k, mix_off k] at this
      exact this.symm
    · exact (pr_false _ (not_exists.1 h)).trans_le (by positivity)
end Vrf.Hash.SelfSalt
