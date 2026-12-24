import Vrf.Vole.AesHide.Proof.Quantum.EndsSame
import Vrf.Vole.AesHide.Proof.Weigh
/-! # From the prover on the planted table to the simulator with the witness -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {s : P.St} {w : Bits P.S.Wit}

theorem refill (ok : P.Ok) (ex : P.G.Exact) (ω : Ω P) (p : Plan P) (i c) (F : Open P × P.S.Draws → Rest P → ℝ≥0∞)
    (hF : ∀ o d d' Y, F (o, d) Y = F (o, d') Y) :
    (mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) (F x)) =
      mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) fun r => F x (fill (made ω s w (p, x) i c).unseen r) := by
  rw [mean_unif_prod, mean_unif_prod]
  refine mean_congr _ fun o _ => ?_
  obtain ⟨d₀⟩ : Nonempty P.S.Draws := inferInstance
  simp only [fun d => hF o d d₀, fun d => funext (hF o d d₀), mean_const]
  have u := steps.oneToOne P.S P.R (Z P) (V P) (ops P) (tab ω) (say s) w (ω.1 (.salt s)) c (seeds ω (ω.1 (.salt s)) c o) ex
  have l (y : P.S.Left) : y = fun _ => 0 := funext fun j => (j.2 (ok.lead _)).elim
  have u' : Bijective fun d : P.S.Draws => (made ω s w (p, o, d) i c).unseen :=
    u.comp (f := fun d => (d, fun _ => 0)) ⟨fun _ _ h => congrArg Prod.fst h, fun y => ⟨y.1, Prod.ext rfl (l _).symm⟩⟩
  exact ((mean_unif_congr (Equiv.ofBijective _ u') fun X => mean (unif (Rest P)) fun r => F (o, d₀) (fill X r)).trans
    (mean_fill ok _)).symm
theorem made_draws (ω : Ω P) (p : Plan P) (o d d' i c) : let m := made ω s w (p, o, d) i c; let m' := made ω s w (p, o, d') i c
    m.key = m'.key ∧ m.arg = m'.arg ∧ m.ans = m'.ans ∧ m.coin = m'.coin := by
  refine ⟨funext fun j => (made_key ..).trans (made_key ..).symm, funext fun j => ?_, ?_, ?_⟩
  · rcases j with p | p | e
    · rfl
    · rfl
    · exact congrArg (· + _) ((made_lab ..).trans (made_lab ω s w (p, o, d') i c e.1).symm)
  · funext r j; rcases j with p | p | e <;> rfl
  · funext r j; rcases j with p | p <;> rfl

variable [Fintype (Pt P)]
/-- The five digests, from the simulator's draws. -/
def split5 (δ : Blk) : Five ≃ Dg × (Dg × Dg × Dg) × Blk × Blk where
  toFun D := (D 0, (D 2, D 3, D 4), fun i => D 1 ⟨i, by omega⟩, (fun i : Fin 128 => D 1 ⟨i + 128, by omega⟩) + δ)
  invFun y := ![y.1, halves y.2.2.1 (y.2.2.2 + δ), y.2.1.1, y.2.1.2.1, y.2.1.2.2]
  left_inv D := funext fun i => by
    match i with
    | 0 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    | 1 =>
      funext i
      show halves _ _ i = _
      simp only [halves, add_assoc, blk_add_self, add_zero]
      split
      · rfl
      · congr 1; ext; simp; omega
  right_inv y := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => dif_pos i.2) ?_))
    have : (fun i : Fin 128 => halves y.2.2.1 (y.2.2.2 + δ) ⟨i + 128, by omega⟩) = y.2.2.2 + δ := funext fun i => by
      simp [halves]
    exact (congrArg (· + δ) this).trans (by rw [add_assoc, blk_add_self, add_zero])
theorem mean_lots (δ : Blk) (G : Lot P → Open P × P.S.Draws → ℝ≥0∞) :
    (mean (unif Dg) fun σ => mean (lots σ) fun t => mean (unif (Open P × P.S.Draws)) (G t)) =
    mean (unif Five) fun D => mean (unif (Ω P)) fun B => mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) fun r =>
      G (lotOf D δ B r) x := by
  simp only [lots, mean_map, mean_bind]
  refine .trans ?_ (mean_unif_congr (split5 δ) fun y => mean (unif (Ω P)) fun B => mean (unif (Open P × P.S.Draws)) fun x =>
    mean (unif (Rest P)) fun r => G ⟨(y.1, y.2.1), B, r, y.2.2.1, y.2.2.2⟩ x).symm
  rw [mean_unif_prod (α := Dg)]
  refine mean_congr _ fun σ _ => ?_
  rw [mean_unif_prod (α := Dg × Dg × Dg) (β := Blk × Blk)]
  refine mean_congr _ fun D _ => ?_
  rw [mean_comm (unif (Blk × Blk)) (unif (Ω P))]
  refine mean_congr _ fun B _ => ?_
  rw [mean_comm (unif (Rest P)) (unif (Blk × Blk))]
  exact mean_congr _ fun _ _ => mean_comm _ _ _
theorem mean_final (u : Ω P) (ψ : Option (Proof (ops P)) × Ω P → ℝ≥0∞) : mean (final₀ s w u) ψ =
    mean (unif Five) fun D => mean (unif (Ω P)) fun B => mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) fun r =>
      ψ ((keptOn s (lotOf D (w ∘ .inl) B r) x u).map (·.m.π), after s w (D 0) (keptOn s (lotOf D (w ∘ .inl) B r) x u) u) := by
  obtain ⟨G, hG⟩ : ∃ G : Dg → Lot P → Open P × P.S.Draws → ℝ≥0∞, ∀ σ t x,
    ψ ((keptOn s t x u).map (·.m.π), after s w σ (keptOn s t x u) u) = G σ t x := ⟨_, fun _ _ _ => rfl⟩
  simp only [final₀, final, mean_map, mean_bind, hG]
  refine .trans ?_ (mean_lots (w ∘ .inl) fun t => G t.D.1 t)
  simp only [lots, mean_map, mean_bind]

omit [Fintype (Pt P)] in
theorem equal_le {i : Fin 5} (h : i ≠ 1) : mean (unif Five) (fun D => ind (D i = D 1)) ≤ 1 / 2 ^ 256 := by
  refine le_trans (mean_mono _ fun D _ => ind_mono fun a => ?_) ((mean_shift_group (fun D : Five => D i - D 1)
    (fun t => Equiv.addRight (Pi.single i t)) (fun t D => ?_) 0).trans_eq ?_)
  · exact sub_eq_zero.2 a
  · simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm]; abel
  · rw [card_Dg]; norm_num
theorem stuck_eq (h : Dg) : mean (unif (Ω P)) (fun B => ind ((faker P).found (planOf h B) = none)) = .ofReal (faker P).stuck := by
  let put (a : Plan P) (B : Ω P) : Ω P := (fun
    | .delta h' i => if h' = h then a.2 i else B.1 (.delta h' i) | z => B.1 z, B.2.1, update B.2.2 h a.1)
  have e1 (a B) : planOf h (put a B) = a := Prod.ext (update_self ..) (funext fun _ => if_pos rfl)
  rw [← mean_swap (planOf h) put e1 (fun a B => ?_)]
  · simp only [e1, mean_const]
    rw [Faker.stuck, mean_ind, ENNReal.ofReal_toReal]; rfl
    rw [← mean_ind]; exact mean_ind_ne_top _ _
  · refine Prod.ext (funext fun z => ?_) (Prod.ext rfl ?_)
    · cases z <;> try rfl
      rename_i h' i
      by_cases e : h' = h
      · subst e; exact if_pos rfl
      · exact (if_neg e).trans (if_neg e)
    · simp [put, planOf]

omit [Fintype (Pt P)] in
theorem inner_le (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (rel : P.R.Holds (say s) w) (n0 : w ∘ .inl ≠ 0)
    (n1 : w ∘ .inl ≠ num 1) (u : Ω P) (ψ : Option (Proof (ops P)) × Ω P → ℝ≥0∞) (hψ : ∀ y, ψ y ≤ 1) (D : Five) (B : Ω P) :
    (mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) fun Y => let m := madeOn D s w x (fresh D B u)
      ψ (runW (some ∘ D) ((ops P).prove (say s) w) (lay univ m.key m.arg (m.ans Y)
        (if D 0 = D 1 ∨ D 4 = D 1 then fresh D B u else spend (D 1) (m.coin Y) (fresh D B u))))) ≤
    (mean (unif (Open P × P.S.Draws)) fun x => mean (unif (Rest P)) fun r =>
      ψ ((keptOn s (lotOf D (w ∘ .inl) B r) x u).map (·.m.π), after s w (D 0) (keptOn s (lotOf D (w ∘ .inl) B r) x u) u)) +
    (ind ((faker P).found (planOf (D 4) B) = none) + ((148 ^ 2 / 2 ^ 129 + nvHide P / 2 ^ 128) +
      (ind (D 0 = D 1) + ind (D 2 = D 1) + ind (D 3 = D 1) + ind (D 4 = D 1)))) := by
  have one {a b : ℝ≥0∞} (h : 1 ≤ b) : a ≤ 1 → ∀ c, a ≤ c + b := fun l c => l.trans (h.trans le_add_self)
  have top := mean_le_one (unif (Open P × P.S.Draws)) (g := fun x => mean (unif (Rest P)) fun Y =>
    let m := madeOn D s w x (fresh D B u)
    ψ (runW (some ∘ D) ((ops P).prove (say s) w) (lay univ m.key m.arg (m.ans Y)
        (if D 0 = D 1 ∨ D 4 = D 1 then fresh D B u else spend (D 1) (m.coin Y) (fresh D B u))))) fun _ => mean_le_one _ fun _ => hψ _
  by_cases h0 : D 0 = D 1
  · exact one (by rw [ind_pos h0]; exact le_add_left (le_add_left (le_add_right (le_add_right le_self_add)))) top _
  by_cases h2 : D 2 = D 1
  · exact one (by rw [ind_pos h2]; exact le_add_left (le_add_left (le_add_right (le_add_right le_add_self)))) top _
  by_cases h3 : D 3 = D 1
  · exact one (by rw [ind_pos h3]; exact le_add_left (le_add_left (le_add_right le_add_self))) top _
  by_cases h4 : D 4 = D 1
  · exact one (by rw [ind_pos h4]; exact le_add_left (le_add_left le_add_self)) top _
  have pl : planOf (D 4) B = planOf (D 4) (fresh D B u) := (plan_fresh (δ := 0) (r := 0)).symm
  rw [pl]
  rcases f : (faker P).found (planOf (D 4) (fresh D B u)) with _ | ⟨i, c⟩
  · exact one (by rw [ind_pos rfl]; exact le_self_add) top _
  clear top
  simp only [madeOn, f, Option.getD_some, if_neg (not_or.2 ⟨h0, h4⟩)]
  have sm := fun x r => @same P s w D B u r ok ex gr rel x i c f h0 h2 h3 h4 _ rfl
  have cl := clash_le (ω := cover (some ∘ D) (fresh D B u)) (s := s) (w := w) steps ok ex (planOf (D 4) (fresh D B u)) i c
  have st := struck_le (cover (some ∘ D) (fresh D B u)) s w n0 n1 u.2.1 (planOf (D 4) (fresh D B u)) i c
  rw [refill (s := s) (w := w) ok ex (cover (some ∘ D) (fresh D B u)) (planOf (D 4) (fresh D B u)) i c _ fun o d d' Y => by
    obtain ⟨a, b, c, d⟩ := made_draws (s := s) (w := w) (cover (some ∘ D) (fresh D B u)) (planOf (D 4) (fresh D B u)) o d d' i c
    rw [a, b, c, d]]
  refine le_trans ?_ (add_le_add le_rfl (le_add_left (le_add_right (add_le_add cl st))))
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun x _ => ?_
  rw [Made.clash, ← mean_add, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  have sm := sm x r
  generalize made (cover (some ∘ D) (fresh D B u)) s w (planOf (D 4) (fresh D B u), x) i c = m at sm ⊢
  by_cases inj : Injective (m.coin (fill m.unseen r))
  swap
  · exact one (by rw [ind_pos inj]; exact le_self_add) (hψ _) _
  by_cases miss : Struck (cover (some ∘ D) (fresh D B u)) u.2.1 m (fill m.unseen r)
  · exact one (by rw [ind_pos miss]; exact le_add_self) (hψ _) _
  exact (congrArg ψ (sm inj miss)).le.trans le_self_add

omit [Fintype (Pt P)] in
theorem ends' (close : Moves.Close) : Ends' := by
  intro P _ G RG _ side wit p j q d h n ok ex gr val pl
  have s0 : 0 ≤ (faker P).stuck := ENNReal.toReal_nonneg
  refine close _ _ _ _ _ _ _ side tab _ _ p n _ (by positivity) (by convert pl.2 using 2; rename_i c; cases c <;> rfl) fun s u ψ hψ => ?_
  unfold serving
  rcases e : wit s with _ | w
  · exact le_self_add
  obtain ⟨rel, n0, n1⟩ := val s w e
  simp only [Option.elim_some]
  rw [mean_final]
  simp only [slotH, mean_bind, mean_map]
  refine (mean_mono _ fun D _ => mean_mono _ fun B _ => inner_le ok ex gr rel n0 n1 u ψ hψ D B).trans ?_
  simp only [mean_add, mean_const, stuck_eq]
  refine add_le_add le_rfl ?_
  have a := @equal_le
  have fr (a b : ℕ) : (a : ℝ≥0∞) / 2 ^ b = .ofReal (a / 2 ^ b) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add s0 (by positivity), add_assoc (ENNReal.ofReal _), add_assoc (ENNReal.ofReal _)]
  refine add_le_add le_rfl (add_le_add (add_le_add ?_ (fr _ _).le) ?_)
  · have := fr (148 ^ 2) 129
    rw [Nat.cast_pow, Nat.cast_pow] at this
    exact this.le
  · refine (add_le_add (add_le_add (add_le_add (a (by decide)) (a (by decide))) (a (by decide))) (a (by decide))).trans ?_
    refine le_trans ?_ (fr 10 256).le
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (by norm_num) _
end Vrf.Vole.Cipher
