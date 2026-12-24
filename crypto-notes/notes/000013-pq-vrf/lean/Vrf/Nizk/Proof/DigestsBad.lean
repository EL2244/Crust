import Vrf.Nizk.Proof.DigestsClash
/-! # Two-step hashes: the chance of a clash in a whole run -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P α σ : Type} {RG : G → Type} {V : Z → Type}
namespace Digests
variable {δ : Digests V} {ok : δ.Mark → Prop} (ex : Log V → S → P → Option W)
variable (δ) in
def marked (z : Z) : Bool := (δ.ι.split z).isLeft
def isRight : Mix G Z δ.Pt S P → Bool | .right _ => true | _ => false
def isMarked : Mix G Z δ.Pt S P → Bool | .left z => δ.marked z | _ => false
theorem partsOf_e (τ : δ.Mark) : δ.partsOf (δ.ι.e τ) = List.ofFn (δ.parts τ.1 τ.2) := by rw [partsOf, Into.split_e]
theorem partsOf_rest (y : δ.ι.Rest) : δ.partsOf y.1 = [] := by rw [partsOf, Into.split_rest]
theorem marked_e (τ : δ.Mark) : δ.marked (δ.ι.e τ) = true := by rw [marked, Into.split_e]; rfl
theorem marked_rest (y : δ.ι.Rest) : δ.marked y.1 = false := by rw [marked, Into.split_rest]; rfl
theorem partsOf_le {κ} (hκ : ∀ b, δ.k b ≤ κ) (z : Z) : (δ.partsOf z).length ≤ κ * (δ.marked z).toNat := by
  induction z using δ.ι.cases with
  | h τ => simpa [partsOf_e, marked_e] using hκ _
  | h' y => simp [partsOf_rest]
theorem translate_congr {H g : δ.A → δ.D} {s : δ.Desk} (e : ∀ a ∈ s.K, H a = g a) (c : Mix G Z δ.Pt S P)
    (hc : ∀ a, c ≠ .right (.inner a)) : translate (RG := RG) ok ex H c s = translate ok ex g c s := by
  rcases c with _ | _ | (a | ⟨b, d⟩ | _) | _ <;> try rfl
  · exact (hc a rfl).elim
  · have : Fits H (· ∈ s.K) ⟨b, d⟩ = Fits g (· ∈ s.K) ⟨b, d⟩ := funext fun p => propext
      ⟨fun h => h.congr fun a i => ⟨i, (e a i).symm⟩, fun h => h.congr fun a i => ⟨i, e a i⟩⟩
    simp only [translate, this]
theorem translate_step {κ} (hκ : ∀ b, δ.k b ≤ κ) (g : δ.A → δ.D) (s : δ.Desk) (c : Mix G Z δ.Pt S P)
    (hc : ∀ a, c ≠ .right (.inner a)) : Leaves (fun r => r.2.K = s.K ∧ r.2.T.length ≤ s.T.length + κ * (isMarked c).toNat ∧
      r.2.U.length ≤ s.U.length + (isRight c).toNat ∧ (Clash ok g (· ∈ s.K) r.2.U → Clash ok g (· ∈ s.K) s.U))
      (translate (RG := RG) ok ex g c s) := by
  rcases c with _ | z | (a | ⟨b, d⟩ | _) | _
  · exact fun _ => ⟨rfl, Nat.le_add_right .., Nat.le_add_right .., id⟩
  · exact fun _ => ⟨rfl, by simpa [isMarked, add_comm] using partsOf_le hκ z, Nat.le_add_right .., id⟩
  · exact (hc a rfl).elim
  · simp only [translate]
    rcases find_cases fun p => ok ⟨b, p⟩ ∧ Fits g (· ∈ s.K) ⟨b, d⟩ p with ⟨e, h⟩ | ⟨p, e, -⟩ <;> rw [e]
    swap
    · exact fun _ => ⟨rfl, Nat.le_add_right .., Nat.le_add_right .., id⟩
    · refine fun _ => ⟨rfl, Nat.le_add_right .., le_rfl, fun c => c.imp_right ?_⟩
      rintro ⟨o, i, p, x⟩
      rcases List.mem_cons.1 i with rfl | i
      exacts [(h p x).elim, ⟨o, i, p, x⟩]
  · exact fun _ => ⟨rfl, Nat.le_add_right .., Nat.le_add_right .., id⟩
  · exact ⟨rfl, Nat.le_add_right .., Nat.le_add_right .., id⟩

variable [Fintype δ.A] (pos : δ.A → ℕ) (hpos : ∀ b p j, pos (δ.parts b p j) = j.val) {κ : ℕ} (hκ : ∀ b, δ.k b ≤ κ)
include hpos hκ
theorem bad_from (h : (c : (G ⊕ δ.Out) ⊕ Z) → σ → PMF (Two (Two RG δ.OutV) V c × σ)) (M : δ.Game RG S P W α) {n m : ℕ}
    (hn : Law.Calls isRight M n) (hm : Law.Calls isMarked M m) (s : δ.Desk) (u : σ) (D : Finset δ.A) (g : δ.A → δ.D)
    (hD : ∀ a, a ∈ s.K ↔ a ∈ D) :
    mean (unif (δ.A → δ.D)) (fun H => mean (lawWith h (M.serve (translate ok ex (D.piecewise g H)) s) u) fun r =>
      ind (Bad ok (D.piecewise g H) r.1.2)) ≤ ind (Clash ok g (· ∈ D) s.U) +
      ((s.T.length + (n + κ * m)) * (D.card + s.T.length + s.U.length + (n + κ * m)) : ℕ) * (Fintype.card δ.D : ℝ≥0∞)⁻¹ := by
  induction M generalizing n m s u D g with
  | ret a =>
    simp only [Prog.serve, lawWith, mean_pure, Bad, hD]
    exact (clash_end pos hpos _ D g _).trans (add_le_add le_rfl (cast_mul_le (Nat.mul_le_mul (by omega) (by omega)) _))
  | draw d k ih =>
    simp only [Prog.serve, lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b (hn b hb) (hm b hb) s u D g hD
  | ask c k ih =>
    by_cases hc : ∃ a, c = .right (.inner a)
    · obtain ⟨a, rfl⟩ := hc
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
      have run : ∀ H, (Prog.ask (Mix.right (.inner a)) k).serve (translate (RG := RG) ok ex H) s =
          (k (H a)).serve (translate ok ex H) { s with K := a :: s.K } := fun _ => rfl
      simp only [run]
      by_cases ha : a ∈ D
      · simp only [Finset.piecewise_eq_of_mem _ _ _ ha]
        refine (ih _ (hn.2 _) (hm.2 _) { s with K := a :: s.K } u D g fun x => ?_).trans ?_
        · simp only [List.mem_cons, hD]; exact ⟨fun h => h.elim (· ▸ ha) id, .inr⟩
        · gcongr <;> simp [isRight, isMarked]
      · rw [mean_new ha g fun H => mean (lawWith h ((k (H a)).serve (translate ok ex H) _) u) fun r => ind (Bad ok H r.1.2)]
        simp only [Finset.piecewise_insert_self, update_self]
        refine (mean_mono _ fun v _ => ih v (hn.2 v) (hm.2 v) { s with K := a :: s.K } u _ _ (by simp [hD])).trans ?_
        rw [mean_add_const, Finset.card_insert_of_notMem ha]
        refine (add_le_add_left (clash_new pos hpos ha g _) _).trans ?_
        rw [add_assoc, ← add_mul, ← Nat.cast_add]
        gcongr
        simp only [isRight, isMarked, Bool.toNat_true, Bool.toNat_false, Nat.add_sub_cancel, Nat.sub_zero]
        nlinarith [Nat.zero_le (κ * m)]
    · have hc' : ∀ a, c ≠ .right (.inner a) := fun a e => hc ⟨a, e⟩
      have run : ∀ H, (Prog.ask c k).serve (translate (RG := RG) ok ex (D.piecewise g H)) s = translate ok ex g c s >>= fun r =>
          (k r.1).serve (translate ok ex (D.piecewise g H)) r.2 := fun H => by
        rw [← translate_congr ex (H := D.piecewise g H) (fun a i => Finset.piecewise_eq_of_mem _ _ _ ((hD a).1 i)) c hc']; rfl
      simp only [run, mean_lawWith_seq]
      rw [mean_comm]
      refine mean_le _ fun r hr => ?_
      obtain ⟨e, t, l, cl⟩ := lawWith_leaves (translate_step ex hκ g s c hc') u r hr
      refine (ih _ (hn.2 _) (hm.2 _) r.1.2 r.2 D g (e ▸ hD)).trans (add_le_add (ind_mono ?_) ?_)
      · simpa only [hD] using cl
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm.1
        simp only [Nat.add_sub_cancel, mul_add κ]
        exact cast_mul_le (Nat.mul_le_mul (by omega) (by omega)) _
theorem bad_le (E : Env ((G ⊕ δ.Out) ⊕ Z) (Two (Two RG δ.OutV) V)) (M : δ.Game RG S P W α) {n m : ℕ}
    (hn : Law.Calls isRight M n) (hm : Law.Calls isMarked M m) :
    mean (unif (δ.A → δ.D)) (fun H => E.law ((fun r => Bad ok H r.2) <$> M.serve (translate ok ex H) ⟨[], [], [], []⟩) True) ≤
      ((n + κ * m) ^ 2 : ℕ) * (Fintype.card δ.D : ℝ≥0∞)⁻¹ := by
  simp only [Env.law_true, mean_lawWith_map]
  rw [mean_comm]
  refine mean_le _ fun u _ => ?_
  simpa [Clash, ind, sq] using bad_from (ok := ok) ex pos hpos hκ E.answer M hn hm ⟨[], [], [], []⟩ u ∅ (Classical.arbitrary _) (by simp)
end Digests
end Vrf.Nizk
