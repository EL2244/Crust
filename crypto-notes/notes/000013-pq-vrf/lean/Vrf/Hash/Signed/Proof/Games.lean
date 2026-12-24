import Vrf.Hash.Signed.Proof.Side
import Vrf.Hash.Signed.Proof.Priced
import Vrf.Hash.Lottery.Main
/-! The three games, from the lemma and Theorem 3. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Common.Prog Quantum Quantum.Textbook Clock Lottery
variable {I X Q Msg Pk ι N α β : Type} {R : Q → Type} {s : Shape} {n k a : ℕ}

theorem ends [∀ x, Nonempty (R x)] : Prog Q R α → Nonempty α
  | .ret x => ⟨x⟩
  | .draw l f => ends (f l.support_nonempty.some)
  | .ask _ f => ends (f (Classical.arbitrary _))
theorem two {Q' : Type} {R' : Q' → Type} [∀ x, Nonempty (R x)] [∀ x, Nonempty (R' x)] (c) : Nonempty (Two R R' c) := by
  cases c <;> infer_instance
theorem rom_pr (p : Calls X Prop) : (rom X).Pr p = pr (random p) id := by
  rw [Env.Pr, rom, Env.law_random, Delay.pr_true']; rfl
theorem rom_map (p : Calls X α) (E : α → Prop) : (rom X).Pr (E <$> p) = pr (random p) E := by
  rw [Env.Pr, Env.law_map, Delay.pr_true', Delay.pr_map, rom, Env.law_random]; rfl
theorem tail {p : Prog Q R α} {E : α → Prop} {P : Prop} (h : ∀ x, E x → P) : (E <$> p).Below (pure P) := fun σ g u => by
  simp only [mean_lawWith_map, lawWith_pure, mean_pure]
  exact mean_le _ fun r _ => ind_mono (h r.1)
/-- The signature checks only remove outputs. -/
theorem fewer (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (E : Half → Clock.Point s (Pk × Msg) ↪ X) (pk)
    (on : ι → Key s × Node × Beacons) (l : Fin k → ι × Claim T s Msg) {P : _ → Prop} (h : ∀ L L', L ⊆ L' → P L → P L') :
    (P <$> accepted T f E pk on l).Below (P <$> T.accepted f (fun i => ((on i).1.1, (on i).2)) fun j => ((l j).1, (l j).2.1)) := by
  simp only [accepted, Terms.accepted, ← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun y => ?_
  rw [bind_pure_comp]
  refine tail fun b => h _ _ fun z hz => ?_
  simp only [List.reduceOption_mem_iff, List.mem_ofFn] at hz ⊢
  obtain ⟨j, e⟩ := hz
  split_ifs at e; exact ⟨j, e⟩
theorem forked (T : Terms) (L L') (h : L ⊆ L') : T.Forked L → T.Forked L' := by
  rintro (⟨t, y, y', a, b, c⟩ | ⟨w, a⟩)
  · exact .inl ⟨t, y, y', h a, h b, c⟩
  · exact .inr ⟨w, a.trans_le (Finset.card_le_card (Finset.filter_subset_filter _ fun x hx =>
      List.mem_toFinset.2 (List.map_subset _ h (List.mem_toFinset.1 hx))))⟩
theorem Side.Costs.mono {S : Side I X} {a b a' b'} (h : S.Costs a b) (u : a ≤ a') (v : b ≤ b') : S.Costs a' b' :=
  let ⟨r, x, y⟩ := h
  ⟨r, fun i => ⟨Law.calls_mono (x i).1 u, (x i).2⟩, fun c z w => ⟨Law.calls_mono (y c z w).1 v, (y c z w).2⟩⟩
theorem plays_map {o : Q → Bool} {q d h} {A : I → Prog Q R α} (u : Delay.Plays o q d h A) [Nonempty β] [∀ x, Nonempty (R x)] (g : α → β) :
    Delay.Plays o q d h fun i => g <$> A i := by
  obtain ⟨B, cap, same⟩ := u
  have p : Qrom.Played _ _ 1 q d h A := ((Qrom.playing.1 _ _ _ _ _ _ 1 q d h).2.2.2.2 _
    ((Qrom.playing.1 _ _ _ _ _ _ 1 q d h).1 B _ cap (fun _ x => x) fun _ x => x)).2.1 _ id A same
  obtain ⟨C, m, e⟩ := Qrom.playing.2.1 _ _ _ _ _ _ _ _ A ⟨Unit, fun i => pure (i, ()), fun x u => (·, u) <$> call x, fun a _ => pure (g a)⟩
    _ _ o o 1 q d h 1 0 0 0 p (fun x s hx => ⟨call x, by rw [if_pos hx]; exact reads hx, rfl⟩)
    (fun i => Delay.own_zero (fun x _ hx => by exact ⟨by simp [hx], fun _ => trivial⟩) ..) fun _ _ => trivial
  refine ⟨C, ⟨m.1, fun i => (m.2 i).mono (fun _ u => u.plain) le_rfl le_rfl (by omega)⟩, fun i => .trans (.of_eq ?_) (e i)⟩
  simp only [Code.run, pure_bind]
  induction A i with
  | ret x => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
/-- The reduction adds c + b r classical hashes. -/
def Absorbed (S : Side I X) (c b : ℕ) : Prop := ∀ (Q α : Type) (R : Q → Type) (hash : X → Prog Q R Node) (A : S.Player R α)
  (o : Q → Bool) (q d h r : ℕ), (∀ x, Law.Calls o (hash x) 1) →
    (Side.Counts o h r A → ∀ i, Law.Calls o ((S.inside hash).run A i) (h + c + b * r)) ∧
    ∀ [Nonempty α] [∀ c, Nonempty (Two R S.Reply c)], Side.Plays o q d h r A →
      Delay.Plays o q d (h + c + b * r) ((S.inside hash).run A)
theorem absorbed {S : Side I X} {c b} (hc : S.Costs c b) : Absorbed S c b :=
  fun _ _ _ hash A o q d h r => (absorbs _ _ _ _ _ S hash A).2 o c b q d h r hc
/-- A claim of the form `Bias.Both` that respects laws passes to players beside S. -/
theorem both {S : Side Unit X} [∀ x, Nonempty (R x)] [∀ x, Nonempty (S.Reply x)] {o : Q → Bool} {hash : X → Prog Q R Node} {c b}
    (hc : Absorbed S c b) (h1 : ∀ x, Law.Calls o (hash x) 1) (g : α → β) {P : Bool → Prog Q R β → ℕ → Prop}
    (same : ∀ x (A A' : Prog Q R β) q, A.Same A' → P x A' q → P x A q) (h : Bias.Both o (P false) (P true))
    {P' : Bool → S.Player R α → ℝ → Prop} (i : ∀ x A (q : ℕ), P x (g <$> (S.inside hash).run A ()) q → P' x A q) : Both S o c b P' := by
  refine ⟨fun A q r u => ?_, fun A q d h' r u => ?_⟩
  · exact_mod_cast i _ A _ (h.1 _ _ (Law.calls_map.2 ((hc _ _ _ hash A o 0 0 q r h1).1 u ())))
  · have := two (R := R) (R' := S.Reply)
    have : Nonempty α := ends ((S.inside hash).run A ())
    have : Nonempty β := this.map g
    obtain ⟨B, cap, e⟩ := plays_map ((hc _ _ _ hash A o q d h' r h1).2 u) g
    have := i _ A _ (same _ _ _ _ (e ()) (h.2 B _ _ _ cap))
    simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using this

variable (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (E : Half → Clock.Point s (Pk × Msg) ↪ X) (pk : Node × s.Roots → Pk)
theorem serve_unit (p : Calls X α) : p.serve (fun x (u : Unit) => (·, u) <$> call x) () = (·, ()) <$> p := by
  induction p with
  | ret x => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem noFork' {S : Side Unit X} [∀ x, Nonempty (S.Reply x)] {c b} (hc : Absorbed S c b) : NoFork T f E pk S c b := fun k => by
  refine both (hash := call) hc (calls_call (R := fun _ => Node) _) (fun σ => ((σ.1.1.1, σ.1.2), fun j => ((σ.2 j).1, (σ.2 j).2.1)))
    (P := fun x A q => let N : ℝ := q + k * T.checks; T.forks f k A ≤ if x then 30 * N ^ 3 / 2 ^ 256 else 3 * N ^ 2 / 2 ^ 256)
    (fun x A A' q e h => ?_) (games.2.1 X T f k) fun x A q h => le_trans ?_ h
  · exact (congrArg (pr · _) ((Prog.Same.left e _).lazy_eq _ _)).trans_le h
  · rw [forks, joint S call A _ fun _ _ => rfl, Terms.forks, ← rom_map, Code.run, pure_bind, serve_unit, bind_map_left, bind_map_left,
      _root_.map_bind]
    exact (Below.right _ fun σ => fewer T f E pk _ _ (forked T)).pr _
theorem late_eq {K B : Type} (χ : K → PMF B) (last : K × B → α → Calls X Prop) (A) :
    (rom X).Pr ((late χ last).run (fun _ => A) ()) = Bias.late χ last A := rom_pr _
theorem late_map {K B : Type} (χ : K → PMF B) (last : K × B → β → Calls X Prop) (g : α → β) (A) :
    Bias.late χ last (g <$> A) = (rom X).Pr ((late χ fun z x => last z (g x)).run (fun _ => A) ()) := by
  rw [Bias.late, Delay.serve_map, bind_map_left, late_eq]; rfl
theorem late_same {K B : Type} (χ : K → PMF B) (last : K × B → α → Calls X Prop) {A A' : Bias.Owner X Node K B α} (e : A.Same A') :
    Bias.late χ last A = Bias.late χ last A' :=
  congrArg (pr · _) ((Prog.Same.left (Prog.Same.serve e _ _) _).lazy_eq _ _)
theorem within {N c μ P P' e : ℝ} {x} (h : Bias.Within N c μ x P e) (l : P' ≤ P) : Bias.Within N c μ x P' e := by
  cases x; exacts [l.trans h, (Real.sqrt_le_sqrt l).trans h]
theorem unbiased' {S : Side Unit X} [∀ x, Nonempty (S.Reply x)] {c b} (hc : Absorbed S c b) : Unbiased T f E pk S c b :=
  fun N a k χ W μ h0 hμ => by
  have := two (R := fun _ : X => Node) (R' := fun _ : Entry s a N => Beacons)
  refine both (hash := fun x => .ask (Sum.inl x) .ret) hc (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (fun l j => ((l j).1, (l j).2.1))
    (P := fun x A q => Bias.Within (q + k * T.checks + a) (3 / 2 ^ 256) μ x (T.steers f χ W k A) (T.allowed χ W A + a * T.slots * T.slip))
    (fun x A A' q e h => ?_) (games.2.2 X _ T f a k χ W μ h0 hμ) fun x A q h => ?_
  · rwa [Terms.steers, Terms.steersWith, Bias.steers, Terms.allowed, late_same _ _ e, late_same _ _ e]
  · rw [allowed, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]
    rw [Terms.steers, Terms.steersWith, Bias.steers, Terms.allowed, late_map, late_map] at h
    refine within h ?_
    rw [steers, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]
    refine (Below.right _ fun y => Below.right _ fun r => ?_).pr _
    rcases r with ⟨l, _ | z⟩
    exacts [.refl _, fewer T f E pk _ _ fun L L' u ⟨w, x, y⟩ => ⟨w, x, List.Subset.trans y u⟩]
theorem moved {S : Side (Fin n → Node) X} [∀ x, Nonempty (S.Reply x)] {c b} (hc : S.Costs c b) {account B}
    (h : T.Near f account B) : Near T f S account fun q d h r => B q d (h + c + b * r) := fun A q d h' r u => by
  have : ∀ x, Nonempty (T.Reply n x) := fun x => by cases x <;> infer_instance
  have := two (R := fun _ : X => Node) (R' := T.Reply n)
  have := two (R := Two (fun _ : X => Node) (T.Reply n)) (R' := S.Reply)
  rw [real, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]
  exact h _ _ _ _ (((absorbs _ _ _ _ _ S _ A).2 _ c b q d h' r hc fun _ => by exact ⟨le_rfl, fun _ => trivial⟩).2 u)
theorem beside : Beside := fun X Msg Pk s T f c b => ⟨fun _ _ E pk hc => ⟨noFork' T f E pk (absorbed hc), unbiased' T f E pk (absorbed hc)⟩,
  fun n S _ account hc A q d h r u => by exact_mod_cast moved T f hc (secrecy.2.1 X T n f account).2 A q d h r u⟩

theorem replies (s : Shape) (x : Fin n × Ask Msg) : Nonempty (Reply s x) := by
  rcases x with ⟨j, _ | _ | _⟩
  exacts [⟨none⟩, ⟨()⟩, ⟨⟨0, 0, [], 0⟩⟩]
theorem prices : makes (eights 13) = 50356241 ∧ serves (eights 13) = 77841 := by decide +kernel
theorem costs (E : Half → Clock.Point (eights 13) (Pk × Msg) ↪ X) (pk : Node × (eights 13).Roots → Pk) (ρ : Fin n → Half) :
    (signers (fun u => E (ρ u)) (fun (y : Fin n → Node) u => pure (y u)) pk).Costs (n * 2 ^ 26) 77841 := by
  have hc := priced _ _ _ _ _ _ n 0 (fun u => E (ρ u)) (fun (y : Fin n → Node) u => pure (y u)) pk fun _ _ => trivial
  rw [prices.1, prices.2] at hc
  exact hc.mono (Nat.mul_le_mul_left _ (by norm_num)) le_rfl
theorem figure (q d h r : ℕ) (hn : n ≤ 2 ^ 36) : let δ : ℝ := n * 2 ^ oneBeacon.h * oneBeacon.shape.L / 2 ^ 256
    2 * √(q * d * δ) + (h + (n * 2 ^ 26 : ℕ) + (77841 : ℕ) * r) * δ + (n * (2 ^ oneBeacon.h * (oneBeacon.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 +
      n * oneBeacon.slots * oneBeacon.slip ≤ 2 * √(q * d) / 2 ^ 64 + (h + r / 2 ^ 64) / 2 ^ 128 + 2 ^ (-140 : ℤ) := by
  have sl := ((secrecy.2.2.2 oneBeacon (by simp)).1).le
  have hn : (n : ℝ) ≤ 2 ^ 36 := by exact_mod_cast hn
  have e : oneBeacon.h = 0 ∧ oneBeacon.shape.L = 1498 := by decide
  have δ : (n : ℝ) * 2 ^ oneBeacon.h * oneBeacon.shape.L / 2 ^ 256 ≤ 1498 / 2 ^ 220 := by
    rw [e.1, e.2]; push_cast; linarith
  have δ0 : 0 ≤ (n : ℝ) * 2 ^ oneBeacon.h * oneBeacon.shape.L / 2 ^ 256 := by positivity
  have b : n * oneBeacon.slots * oneBeacon.slip ≤ 2 ^ 36 * 2 ^ (-193 : ℤ) := by
    rw [mul_assoc]; exact mul_le_mul hn sl (mul_nonneg (Nat.cast_nonneg _) oneBeacon.slip_nonneg) (by positivity)
  have v : ((n : ℝ) * (2 ^ oneBeacon.h * (oneBeacon.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 ≤ (2 ^ 36 * 1501) ^ 2 / 2 ^ 257 := by
    rw [e.1, e.2]; gcongr; norm_num
  dsimp only
  generalize (n : ℝ) * 2 ^ oneBeacon.h * oneBeacon.shape.L / 2 ^ 256 = z at δ δ0
  have w : √(q * d * z) ≤ √(q * d) / 2 ^ 64 := by
    rw [Real.sqrt_mul' _ δ0, div_eq_mul_inv]; gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, δ.trans (by norm_num)⟩
  have m : ((h : ℝ) + (n * 2 ^ 26 : ℕ) + (77841 : ℕ) * r) * z ≤ (h + 2 ^ 36 * 2 ^ 26 + 77841 * r) * (1498 / 2 ^ 220) := by
    push_cast; gcongr; norm_num
  have g : ((2 : ℝ) ^ 36 * 1501) ^ 2 / 2 ^ 257 + 2 ^ 36 * 2 ^ (-193 : ℤ) + 2 ^ 36 * 2 ^ 26 * (1498 / 2 ^ 220) ≤ 2 ^ (-140 : ℤ) := by
    rw [show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ ..]; norm_num
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have c : ((h : ℝ) + 2 ^ 36 * 2 ^ 26 + 77841 * r) * (1498 / 2 ^ 220) ≤ (h + r / 2 ^ 64) / 2 ^ 128 + 2 ^ 36 * 2 ^ 26 * (1498 / 2 ^ 220) := by
    linarith
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w zero_le_two) (m.trans c)) v) b).trans ?_
  generalize ((2 : ℝ) ^ 36 * 1501) ^ 2 / 2 ^ 257 = x, (2 : ℝ) ^ (-193 : ℤ) = y, (2 : ℝ) ^ (-140 : ℤ) = y' at g ⊢
  rw [mul_div_assoc]; linarith
theorem page : Page := fun X Msg Pk f E pk n ρ => by
  have := replies (n := n) (Msg := Msg) (eights 13)
  refine ⟨(beside X Msg Pk _ _ f _ _).1 _ E pk ((priced _ _ _ _ _ _ n oneBeacon.makes _ _ _ fun _ _ x _ => ?_).mono
    (Nat.mul_le_mul_left _ (by rw [prices.1]; decide)) (by rw [prices.2]; decide)), fun account hn A q d h r u => ?_⟩
  · exact calls_seq (p := ChainTree.key ..) (b := 0) (oneBeacon.plain_key f x).calls fun _ => trivial
  exact ((beside X Msg Pk (eights 13) oneBeacon f (n * 2 ^ 26) 77841).2 n _ account (costs E pk ρ) A q d h r u).trans (figure q d h r hn)
end Vrf.Hash.Signed
