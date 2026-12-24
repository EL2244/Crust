import Vrf.Transparency.Proof.Fresh
/-! # One generation of the AES form is the PRP game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Block
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Function
open scoped ENNReal
variable {X Z Key S B α σ : Type} {V : Z → Type} [AddCommGroup B] [Fintype B] [Fintype Key] [Nonempty Key] [Fintype S]
  [Nonempty S] (E : Key → Equiv.Perm B) (p : Padding X B)
local notation "Hs" => Hashes (fun _ : S => B) X B V

/-- The world with the padding read directly. -/
def flat (H : Env S fun _ => B) (ν : (z : Z) → PMF (V z)) : Host Hs (H.σ × Tab V)
  | .inl (.inl s), u => (H.answer s u.1).map fun r => (r.1, r.2, u.2)
  | .inl (.inr x), u => .pure (p.pad x, u)
  | .inr z, u => (ro ν z u.2).map fun r => (r.1, u.1, r.2)
theorem pr_world (H : Env S fun _ => B) (ν : (z : Z) → PMF (V z)) (q : Prog _ Hs Prop) :
    (world H p ν).Pr q = (mean H.start fun s => out (flat p H ν) q (s, fun _ => none) ind).toReal := by
  rw [pr_eq_out]; congr 1
  simp only [world, Transparency.world, rom, beside, Env.random, mean_map, mean_bind, mean_pure]
  refine mean_congr _ fun s _ => (abs (σ := (H.σ × Tab fun _ : X => B) × Tab V) (fun u => (u.1.1, u.2))
    (fun u => ∀ x v, u.1.2 x = some v → v = p.pad x) ?_ ?_ q ind ((s, fun _ => none), fun _ => none) (by simp)).symm
  · rintro ((c | x) | z) ⟨⟨s, T⟩, W⟩ hs r hr
    · simp at hr; obtain ⟨a, b, -, rfl⟩ := hr; exact hs
    · rcases e : T x with _ | v <;> simp [e, PMF.pure_map] at hr <;> subst hr
      · intro y v; dsimp only; by_cases h : y = x
        · subst h; simp [eq_comm]
        · rw [update_of_ne h]; exact hs y v
      · exact hs
    · simp only [PMF.mem_support_map_iff] at hr; obtain ⟨a, -, rfl⟩ := hr; exact hs
  · rintro ((c | x) | z) ⟨⟨s, T⟩, W⟩ hs ψ
    · simp [flat]
    · rcases e : T x with _ | v <;> simp [flat, e]
      rw [hs x v e]
    · simp only [flat, mean_map]; rfl

local notation "Out" => Prog (((S ⊕ X) ⊕ Z) ⊕ B) (Two Hs fun _ => B)
def pub (a : Option (Pub S B)) : Out (Pub S B) :=
  a.elim (do
    let s ← sample (unif S); let β : B ← call (Sum.inl (Sum.inl (Sum.inl s)))
    let c₀ : B ← call (Sum.inr (p.r₀ + β)); let c₁ : B ← call (Sum.inr (p.r₁ + β))
    pure ⟨s, c₀, c₁, β⟩) pure
def host : (c : Tell ((S ⊕ X) ⊕ Z) X) → Option (Pub S B) → Out (c.Reply Hs B (Pub S B) × Option (Pub S B))
  | .pass c, a => (·, a) <$> call (Sum.inl c)
  | .pub, a => (fun r => (r, some r)) <$> pub p a
  | .label x, a => do let r ← pub p a; let y : B ← call (Sum.inr (p.pad x + r.β)); pure (y, some r)
theorem reduction_eq (D : Teller (fun _ : S => B) X B B (Pub S B) V Prop) :
    reduction p D = Prod.fst <$> D.serve (host p) none := by
  unfold reduction
  dsimp only
  congr 2; funext c s; cases c <;> rfl
/-- The cipher's calls are answered by `π`. -/
def cipher (π : B → B) : (c : ((S ⊕ X) ⊕ Z) ⊕ B) → Prog _ Hs (Two Hs (fun _ => B) c)
  | .inl y => call y | .inr x => pure (π x)
theorem out_reduction (h : Host Hs σ) (π : B → B) (D : Teller (fun _ : S => B) X B B (Pub S B) V Prop) (s φ) :
    out h ((reduction p D).via (cipher π)) s φ = out (under h fun c a => (host p c a).via (cipher π)) D (none, s) φ := by
  rw [reduction_eq, via_map, via_serve, out_serve]

variable {h : Host (Hashes (fun _ : S => B) X B V) σ} (hx : ∀ x s, h (.inl (.inr x)) s = .pure (p.pad x, s)) (j : ℕ)
  (D : Teller (fun _ : S => B) X B B (Pub S B) V Prop) (s : σ) (φ : Prop → ℝ≥0∞)
include hx in
theorem real_eq : mean (unif Key) (fun k => out h ((reduction p D).via (cipher (E k))) s φ) =
    out h (Prod.fst <$> D.serve ((labelling E p).realHost j) none) s φ := by
  simp only [out_reduction, out_serve]
  rw [← kernel (h' := fun k => under h fun c a => (host p c a).via (cipher (E k)))
    (fun u : Option (Key × Pub S B) × σ => (u.1.elim (unif Key) fun k => .pure k.1).map (·, u.1.map (·.2), u.2))
    (fun _ => True) (by simp) ?_ D φ _ trivial]
  · simp
  rintro c ⟨m, s⟩ - ψ
  simp only [mean_map, mean_under]
  rcases c with c | _ | x <;> rcases m with _ | k <;>
    simp [host, pub, cipher, Labelling.realHost, Labelling.key, labelling, mean_lawWith_map, mean_lawWith_seq, lawWith_call,
      lawWith_sample, hx, blockLabel]
  exact mean_comm ..

/-- The values of the permutation that the public key and the labels fix. -/
def known : Option (Pub S B) × List (X × B) → List (B × B)
  | (none, _) => []
  | (some a, T) => T.map (fun r => (p.pad r.1 + a.β, r.2)) ++ [(p.r₁ + a.β, a.c₁), (p.r₀ + a.β, a.c₀)]
theorem ideal_eq : mean (unif (Equiv.Perm B)) (fun π => out h ((reduction p D).via (cipher π)) s φ) =
    out h (Prod.fst <$> D.serve ((labelling E p).idealHost j) (none, [])) s φ := by
  have : Nonempty B := ⟨0⟩
  simp only [out_reduction, out_serve]
  have make : ∀ s (ψ : Pub S B → Equiv.Perm B → σ → ℝ≥0∞),
      mean (given (unif _) (Fits [])) (fun π => mean (lawWith h ((pub p none).via (cipher π)) s) fun r => ψ r.1 π r.2) =
      mean (lawWith h (left (left ((labelling E p).fake j))) s) fun r =>
        mean (given (unif _) (Fits (known p (some r.1, [])))) fun π => ψ r.1 π r.2 := fun s ψ => by
    simp [pub, cipher, labelling, mean_lawWith_map, mean_lawWith_seq, lawWith_call, lawWith_sample, known]
    rw [mean_comm]; refine mean_congr _ fun a _ => ?_
    rw [mean_comm]; refine mean_congr _ fun r _ => ?_
    have h0 : ∃ π : Equiv.Perm B, Fits [] π := ⟨1, by simp [Fits]⟩
    rw [mean_read_new h0 (a := p.r₀ + r.1) (by simp) fun y π => ψ ⟨a, y, π (p.r₁ + r.1), r.1⟩ π r.2]
    simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, given_unif_true]
    refine mean_congr _ fun y _ => ?_
    rw [mean_read_new (fits_new h0 (by simp) (by simp [given_unif_true])) (a := p.r₁ + r.1) (by simp [p.ne])
      fun y' π => ψ ⟨a, y, y', r.1⟩ π r.2]
    simp [eq_comm]
  have made : ∀ s, ∀ r ∈ (lawWith h (left (left ((labelling E p).fake j))) s).support,
      ∃ π, Fits (known p (some r.1, [])) π := fun s r hr => by
    simp only [labelling, left_bind', left_sample, left_call', left_pure', mem_lawWith_seq, mem_lawWith_sample,
      mem_lawWith_pure] at hr
    obtain ⟨_, -, b, -, c₀, -, c₁, ⟨h₁, -⟩, rfl⟩ := hr
    refine fits_new (fits_new (l := []) ⟨1, by simp [Fits]⟩ (by simp) (by simp [given_unif_true])) (by simp [p.ne]) ?_
    simpa [eq_comm] using h₁
  have new : ∀ {a : Pub S B} {T : List (X × B)} {x}, T.find? (·.1 = x) = none → (∀ e ∈ known p (some a, T), e.1 ≠ p.pad x + a.β) ∧
      (labelling (S := S) E p).next a (T.map (·.2)) = given (unif B) fun y => ∀ e ∈ known p (some a, T), e.2 ≠ y := fun {a T x} e => by
    simp only [List.find?_eq_none, decide_eq_true_eq] at e
    constructor
    · simp only [known, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (⟨r, hr, rfl⟩ | rfl | rfl) h
      exacts [e r hr (p.inj (add_right_cancel h)), (p.free x).2 (add_right_cancel h).symm,
        (p.free x).1 (add_right_cancel h).symm]
    · simp only [labelling]; congr 1; funext y
      simp only [known, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, eq_iff_iff]
      constructor
      · rintro ⟨h₀, h₁, h₂⟩ e (⟨r, hr, rfl⟩ | rfl | rfl)
        exacts [fun h => h₂ ⟨r, hr, h⟩, h₁.symm, h₀.symm]
      · exact fun h => ⟨(h _ (.inr (.inr rfl))).symm, (h _ (.inr (.inl rfl))).symm,
          fun ⟨r, hr, e⟩ => h _ (.inl ⟨r, hr, rfl⟩) e⟩
  have label : ∀ (a : Pub S B) T x s (ψ : B → Equiv.Perm B → σ → ℝ≥0∞), (∃ π, Fits (known p (some a, T)) π) →
      mean (given (unif _) (Fits (known p (some a, T)))) (fun π => ψ (π (p.pad x + a.β)) π s) =
      mean (lawWith h ((labelling E p).draw a x T) s) fun r =>
        mean (given (unif _) (Fits (known p (some a, r.1.2)))) fun π => ψ r.1.1 π r.2 := fun a T x s ψ i => by
    unfold Labelling.draw; split
    · rename_i r e
      simp only [mean_lawWith_pure]
      refine mean_congr _ fun π hπ => ?_
      have := (mem_given_unif i).1 hπ (p.pad r.1 + a.β, r.2)
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some e)))
      have e' : r.1 = x := by simpa using List.find?_some e
      rw [← e', this]
    · rename_i e
      rw [mean_lawWith_map, mean_lawWith_sample, (new e).2, mean_read_new i (new e).1 fun y π => ψ y π s]; rfl
  have drawn : ∀ (a : Pub S B) T x s, (∃ π, Fits (known p (some a, T)) π) → ∀ r ∈ (lawWith h ((labelling E p).draw a x T) s).support,
      ∃ π, Fits (known p (some a, r.1.2)) π := fun a T x s i r hr => by
    unfold Labelling.draw at hr; split at hr
    · rw [mem_lawWith_pure] at hr; subst hr; exact i
    · rename_i e
      simp only [mem_lawWith_map, mem_lawWith_sample, (new e).2] at hr
      obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hr
      exact fits_new i (new e).1 hy
  rw [← kernel (h' := fun π : Equiv.Perm B => under h fun c a => (host p c a).via (cipher π))
    (fun u : (Option (Pub S B) × List (X × B)) × σ => (given (unif _) (Fits (known p u.1))).map (·, u.1.1, u.2))
    (fun u => (∃ π, Fits (known p u.1) π) ∧ (u.1.1 = none → u.1.2 = [])) ?_ ?_ D φ _ ⟨⟨1, by simp [Fits, known]⟩, fun _ => rfl⟩]
  · have : Fits (B := B) [] = fun _ => True := by funext π; simp [Fits]
    simp [known, this, given_unif_true]
  · rintro c ⟨⟨m, T⟩, s⟩ ⟨i, i'⟩ r hr
    simp only [under, PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    rcases c with c | _ | x <;> rcases m with _ | a <;>
      simp only [Labelling.idealHost, Labelling.keyless, mem_lawWith_map, mem_lawWith_seq, Option.elim, left_pure',
        mem_lawWith_pure] at hr
    · obtain ⟨_, -, rfl⟩ := hr; exact ⟨i, i'⟩
    · obtain ⟨_, -, rfl⟩ := hr; exact ⟨i, i'⟩
    · obtain ⟨r, hr, rfl⟩ := hr; obtain rfl : T = [] := i' rfl; exact ⟨made s r hr, by simp⟩
    · obtain ⟨_, rfl, rfl⟩ := hr; exact ⟨i, i'⟩
    · obtain ⟨r, hr, r', hr', rfl⟩ := hr; obtain rfl : T = [] := i' rfl
      exact ⟨drawn _ _ _ _ (made s r hr) r' hr', by simp⟩
    · obtain ⟨_, rfl, r', hr', rfl⟩ := hr; exact ⟨drawn _ _ _ _ i r' hr', by simp⟩
  rintro c ⟨⟨m, T⟩, s⟩ ⟨i, i'⟩ ψ
  simp only [mean_map, mean_under]
  rcases c with c | _ | x <;> rcases m with _ | a <;>
    simp only [host, Labelling.idealHost, Labelling.keyless, mean_lawWith_map, mean_lawWith_seq, Option.elim, left_pure',
      via_map, via_bind, via_call, via_pure, cipher, mean_lawWith_pure, lawWith_call]
  · exact mean_comm ..
  · exact mean_comm ..
  · obtain rfl : T = [] := i' rfl; exact make s fun a π t => ψ a (π, some a, t)
  · simp [pub]
  · obtain rfl : T = [] := i' rfl
    refine (make s fun a π t => ψ (π (p.pad x + a.β)) (π, some a, t)).trans (mean_congr _ fun r hr => ?_)
    exact label r.1 [] x r.2 (fun y π t => ψ y (π, some r.1, t)) (made s r hr)
  · simpa [pub] using label a T x s (fun y π t => ψ y (π, some a, t)) i

theorem stray : (labelling (S := S) E p).Stray (Fintype.card Key / (Fintype.card B * (Fintype.card B - 1))) := by
  intro σ h s j
  have : Nonempty B := ⟨0⟩
  have two : 1 < Fintype.card B := Fintype.one_lt_card_iff.2 ⟨_, _, p.ne⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card B = n + 1 := ⟨_, (Nat.sub_add_cancel two.le).symm⟩
  have n0 : n ≠ 0 := by omega
  refine (mass_le (ε := Fintype.card Key * ((Fintype.card B : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹))
    (by simp [ENNReal.mul_eq_top, n0]) ?_).trans_eq (by simp [hn, div_eq_mul_inv, mul_comm]; left; norm_cast)
  simp only [labelling, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure]
  refine mean_le _ fun a _ => mean_le _ fun r _ => ?_
  calc _ ≤ mean (unif B) fun c₀ => mean (given (unif B) (· ≠ c₀)) fun c₁ =>
        ∑ k, ind (c₀ = E k (p.r₀ + r.1)) * ind (c₁ = E k (p.r₁ + r.1)) :=
        mean_mono _ fun c₀ _ => mean_mono _ fun c₁ _ => by
          simpa [ind_and, eq_comm] using ind_exists_mem_le Finset.univ fun k => E k (p.r₀ + r.1) = c₀ ∧ E k (p.r₁ + r.1) = c₁
    _ ≤ ∑ _k : Key, (Fintype.card B : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
        simp only [mean_sum, mean_mul]
        refine Finset.sum_le_sum fun k _ => (mean_mono _ (g' := fun c₀ => ind (c₀ = E k (p.r₀ + r.1)) * (n : ℝ≥0∞)⁻¹)
          fun c₀ _ => ?_).trans_eq (by rw [mean_mul_const, mean_ind_eq, unif_apply])
        gcongr
        rw [mean_ind_eq, given_unif_apply (Fintype.exists_ne_of_one_lt_card two c₀)]
        split_ifs
        · simp [Finset.filter_ne', hn]
        · simp
    _ = _ := by simp

theorem fresh : Fresh := by
  intro X Z Key S B V _ _ _ _ _ _ E p H ν
  refine ⟨stray E p, fun j D => ⟨?_, fun m c => ?_, fun m c => ?_⟩⟩
  · rw [Labelling.fresh_hosts, prp]
    simp only [pr_world, out_sample]
    congr 2 <;> refine mean_congr _ fun s _ => ?_
    · rw [← real_eq E p (fun _ _ => rfl)]; congr! 4 with k; funext c; cases c <;> rfl
    · rw [← ideal_eq E p]; congr! 4 with k; funext c; cases c <;> rfl
  · rw [reduction_eq]
    refine calls_map _ (calls_serve (fun a : Option (Pub S B) => if a.isSome then 0 else 2) ?_ none c)
    rintro (c | _ | x) (_ | a) n <;>
      simp [host, pub, Law.Spends, call, sample, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind]
  · rw [reduction_eq]
    refine calls_map _ (calls_serve (fun a : Option (Pub S B) => if a.isSome then 0 else 1) ?_ none c)
    rintro (c | _ | x) (_ | a) n <;>
      simp [host, pub, Law.Spends, call, sample, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind]
end Vrf.Transparency.Block
