import Vrf.Hash.OneInput.Statement.Messages
import Vrf.Hash.OneInput.Proof.Tested
import Vrf.Hash.OneInput.Proof.Bias
import Vrf.Hash.OneInput.Proof.Correct
import Vrf.Hash.OneInput.Proof.Numbers
import Vrf.Qrom.Normal
import Vrf.Qrom.Played
/-! Keys from the scheme's key generation, and messages by an outer hash. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Quantum Vrf.Core Vrf.Core.Proof Vrf.Qrom Vrf.Qrom.Normal Function
open scoped ENNReal

theorem each_pair (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (n : ℕ) :
    (each n fun _ => (unif A).bind fun a => (unif B).map (a, ·)) =
      (unif (Fin n → A)).bind fun a => (unif (Fin n → B)).map fun b i => (a i, b i) := by
  have : ((unif A).bind fun a => (unif B).map (a, ·)) = unif (A × B) := ext_mean fun φ => by
    simp only [Common.mean_bind, Common.mean_map, mean_unif_prod]
  rw [this, ← unif_pi]
  refine ext_mean fun φ => ?_
  simp only [Common.mean_bind, Common.mean_map]
  rw [← mean_unif_prod fun z : (Fin n → A) × (Fin n → B) => φ fun i => (z.1 i, z.2 i)]
  convert (mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) fun _ => B).symm φ).symm <;> rfl
theorem same_start {X P I Q α σ : Type} [Fintype X] {R : Q → Type} {p p' : Prog X (fun _ => Node) P} (start : ∀ g, fixed g p = fixed g p')
    (f : P → I × σ) {h h' : (x : Q) → σ → Prog X (fun _ => Node) (R x × σ)} {l l' : α → σ → Prog X (fun _ => Node) Prop}
    (a : ∀ x t, h x t = h' x t) (b : ∀ x t, l x t = l' x t) (A : I → Prog Q R α) :
    (rom X).Pr (Code.run ⟨σ, fun _ : Unit => f <$> p, h, l⟩ A ()) = (rom X).Pr (Code.run ⟨σ, fun _ : Unit => f <$> p', h', l'⟩ A ()) := by
  obtain rfl : h = h' := funext₂ a
  obtain rfl : l = l' := funext₂ b
  simp only [pr_rom, Code.run, fixed_bind, fixed_map, start]
theorem map_two {A B C D : Type} (p : PMF A) (q : PMF B) (φ : A → B → C) (f : C → D) :
    (p.bind fun a => q.map (φ a)).map f = p.bind fun a => q.map fun b => f (φ a b) := by
  simp only [PMF.map_bind, PMF.map_comp]; rfl
theorem fixed_users {Z A B C : Type} {V : Z → Type} {g : (z : Z) → V z} {K : Prog Z V B} {p : PMF A} {φ : A → B} (n : ℕ)
    (f : (Fin n → B) → C) (h : fixed g K = p.map φ) :
    fixed g (f <$> each n fun _ => K) = (each n fun _ => p).map fun v => f fun i => φ (v i) := by
  rw [fixed_map, fixed_each g p _ (fun _ => φ) fun _ => h, PMF.map_comp]; rfl
theorem restart {X : Type} [Fintype X] (S : System X fun _ => Node) (p) (start : ∀ g, fixed g S.start = fixed g p) :
    let T := S.recode p S.output S.act S.peek
    (∀ (α : Type) (win : S.Goal α) A, S.chance (rom X) win A = T.chance (rom X) win A) ∧
      (∀ A, S.real (rom X) A = T.real (rom X) A) ∧ ∀ μ A, S.pseudorandom (rom X) μ A = T.pseudorandom (rom X) μ A := by
  intro T
  have host : ∀ x t, S.host x t = T.host x t := by rintro (x | a | a | p) t <;> rfl
  have test (μ r A) : (rom X).Pr ((S.test μ r).run A ()) = (rom X).Pr ((T.test μ r).run A ()) := by
    refine same_start start _ (h := S.tested μ r) (h' := T.tested μ r) ?_ (fun a s => ?_) A
    · rintro (x | c | a) t
      exacts [rfl, congrArg (_ <$> ·) (host ..), rfl]
    · exact congrArg (fun F => Prog.ret (a ∧ ∀ e ∈ s.2.1, F s.1.2.2 e)) (fresh_twin S p S.output S.act S.peek)
  refine ⟨fun α win A => same_start start _ host (fun _ _ => rfl) A, fun A => same_start start _ (h := S.bare.host) (h' := T.bare.host)
    ?_ (fun _ _ => rfl) A, fun μ A => congrArg₂ (· - ·) (test ..) (test ..)⟩
  rintro (x | a | a | p) t <;> rfl
theorem drawn : Drawn := fun Msg X _ s e n b => by
  intro S T
  have start (g) : fixed g S.start = fixed g T.start := by
    have kg : fixed g (scheme s e).keygen = ((unif Half).bind fun a => (unif Node).map (a, ·)).map fun z => (keyI s (g ∘ e) z.2 z.1, z.2) :=
      (congrArg (unif Half).bind (funext fun t => fixed_keygen g t)).trans (map_two (unif Half) (unif Node) (fun a b => (a, b)) fun z => (keyI s (g ∘ e) z.2 z.1, z.2)).symm
    have a := fixed_start e (unif (Fin n → Half)) b g id
    rw [id_map] at a
    have c := fixed_users n (fun k => (fun u => (k u).1, fun u => ((k u).2, (k u).2))) kg
    rw [each_pair, map_two] at c
    exact a.trans c.symm
  exact ⟨start, restart S T.start start⟩

theorem plays_of {I Q α : Type} {R : Q → Type} {o : Q → Bool} {q d c} {p : I → Prog Q R α} (h : Qrom.Played o o 1 q d c p) :
    View.Plays o q d c p := by
  obtain ⟨A, a, b⟩ := h
  exact (View.Plays.quantum A ⟨a.1, fun i => (a.2 i).mono (fun _ u => u.plain) le_rfl le_rfl le_rfl⟩).same b
theorem calls_fewer {Q α : Type} {R : Q → Type} {o o' : Q → Bool} (i : ∀ x, o' x → o x) {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) :
    Law.Calls o' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have : (o' x).toNat ≤ (o x).toNat := by cases e : o' x <;> simp [i x, e]
    exact ⟨this.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem messages : Messages := fun Msg X _ _ s e ok ct n χ b D => by
  intro M
  obtain ⟨still, bound⟩ := outerHash.1 _ _ Node _ _ (system s e χ b) Prod.fst (label s D) (unif Node) (sim s e χ b) (fun _ => unif Node) 1
    (sim_still e χ b)
  have main (A : (onMessages s e χ b D).Player Prop) (q d c N) (hA : Qrom.Played Sum.isLeft Sum.isLeft 1 q d c A)
      (hC : ∀ i, Qrom.Counted (onMessages s e χ b D).mark onHash 1 q d c (A i)) (hN : Sends Sum.isLeft A N) :
      M.delta (world (rom X) _ (unif Node)) (fun _ => unif Node) A ≤
        2 * √(d * q * δ s n) + c * δ s n + rest s χ q d c N + √(work q d c / 2 ^ 256) + Textbook.pr χ (¬ Injective ·) := by
    let B := (toValues (S := system s e χ b) Prod.fst (label s D) (unif Node)).run A
    have p : Qrom.Played Sum.isLeft Sum.isLeft 1 q d c B := by
      have : ∀ x, Nonempty (Two (Normal.Hash (fun _ : X => Node) ((Key × (s.Slot × Msg) × D) × Node) Node) (onMessages s e χ b D).Reply x) := by
        rintro ((x | z) | e | (a | a) | p)
        exacts [⟨0⟩, ⟨0⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, p.elim]
      have := layered _ _ _ _ _ _ _ _ A (toValues (S := system s e χ b) Prod.fst (label s D) (unif Node)) Sum.isLeft Sum.isLeft Sum.isLeft Sum.isLeft
        1 q d c 1 0 0 0 hA (.inr (by rintro (x | x) u; exacts [inferInstanceAs (Finite Node), nomatch u])) ?_
        (fun i => own_zero ?_ _ _) fun _ _ => trivial
      · simpa using this
      · rintro ((x | z) | c) k u
        · refine ⟨_, ?_, rfl⟩; exact ⟨rfl, le_rfl, fun _ => trivial⟩
        · refine ⟨_, ?_, rfl⟩; exact ⟨rfl, zero_le_one, fun _ => trivial⟩
        · cases u
      · rintro (x | e | a | p) k u
        exacts [(u rfl).elim, ⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩, p.elim]
    have sends : Sends Sum.isLeft B N := fun k => by
      refine Law.calls_map.2 (Normal.calls_keeps _ (Hop.calls_add (m := 0) (Core.Proof.calls_serve ?_ (hN k) k) fun _ => by trivial) _)
      rintro ((x | z) | e | a | p) k
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
        ⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩, p.elim]
    have cl : Normal.clash (label s D) (sim s e χ b) (rom X) (fun _ => unif Node) ≤ Textbook.pr χ (¬ Injective ·) := by
      rw [Normal.clash, sim_eq, Bias.pr_mean]
      refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_mono _ fun salt _ => mean_le _ fun ω _ => ind_mono fun h hs => h ?_)
      rintro ⟨⟨u, x⟩, m⟩ ⟨⟨u', x'⟩, m'⟩ k
      simp only [label, Prod.mk.injEq] at k
      obtain ⟨k, rfl, rfl⟩ := k
      rw [hs ((pk_salt u).symm.trans ((congrArg Table.Key.salt k).trans (pk_salt u')))]
    have := bound (rom X) (1 / 2 ^ 256) A 1 q d c (tabled_rom X) (by positivity) (fun _ y => by
      rw [PMF.uniformOfFintype_apply, inv_node, ENNReal.toReal_ofReal (by positivity)]) hC
    rw [Nat.cast_one, one_mul, mul_one_div] at this
    linarith [delta_le ok ct (plays_of p) sends]
  have m₁ : ∀ x, Sum.isLeft x = true → (onMessages s e χ b D).mark x = true := by rintro (x | x) u <;> first | rfl | cases u
  have m₂ : ∀ x : (X ⊕ (Key × (s.Slot × Msg) × D) × Node) ⊕ (onMessages s e χ b D).Ask, onHash x = true → Sum.isLeft x = true := by
    rintro ((x | z) | x) u <;> first | rfl | cases u
  refine ⟨still, fun N => ⟨fun A c h hN => main A 0 0 c N ((plays _ _ _ _ _ _ 1 0 0 c).2.2.1 A h) (fun i => ?_) hN,
    fun A q d c h hN => main _ q d c N ((plays _ _ _ _ _ _ 1 q d c).1 A _ h (fun _ => id) fun _ => id)
      (fun i => (counting.1 _ _ _ _ A _ 1 q d c h).1 i _ _ m₁ m₂) hN⟩⟩
  exact ((plays _ _ _ _ _ _ 1 0 0 c).2.2.2.2 A ((plays _ _ _ _ _ _ 1 0 0 c).2.2.1 A fun i => calls_fewer m₂ (h i))).1 i
theorem slotLevel : SlotLevel := fun n N q d c χ hn hd => by
  obtain ⟨-, ⟨a, b⟩, -⟩ := level Unit n 0 χ hn (by norm_num)
  replace b : rest (ten 10) χ q d c N ≤ _ := le_trans (le_of_eq (by simp only [rest, show miss (ten 10) = 0 from if_pos nofun, mul_zero])) (b q d c)
  have d' : (d : ℝ) ≤ q := by exact_mod_cast hd
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have δ0 := δ_nonneg (s := ten 10) (n := n)
  have u : √(d * q * δ (ten 10) n) ≤ q / 2 ^ 103 := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, sq (q : ℝ), div_eq_mul_one_div]; gcongr; exact a.trans (by norm_num)⟩
  have v : √(c : ℝ) ≤ (c + 1) / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg ((c : ℝ) - 1)]⟩
  have v' : √(q * d : ℝ) ≤ q := Real.sqrt_le_iff.2 ⟨q0, by nlinarith⟩
  have w : √(work q d c / 2 ^ 256) ≤ ((c + 1) / 2 + 2 * q) / 2 ^ 128 := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, work, ← pow_mul]; gcongr⟩
  have x : c * δ (ten 10) n ≤ c / 2 ^ 206 := by rw [div_eq_mul_one_div]; gcongr
  intro s
  split
  · subst q; simp only [Nat.cast_zero] at *; linarith
  · linarith
theorem messagesBind : MessagesBind := fun _ X D s e => by
  refine ⟨fun g n χ b seed salt u c i m π => ?_, fun E A hE => ?_, fun T ρ h0 hT => ?_⟩
  · intro H pk h
    obtain ⟨a, k⟩ := sound _ s H (seed u) (salt u) c i
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun n => by cases h.symm.trans (a.2 n)
    have v : fixed (fun x => g (.inl x)) _ = _ := sim_verify s (Sim.fixed fun x => g (.inl x)) (H := oracle e) (H' := H) (fun _ => rfl) (pk u) c i π
    have w : fixed (fun x => g (.inl x)) _ = _ := sim_eval s (Sim.fixed fun x => g (.inl x)) (H := oracle e) (H' := H) (fun _ => rfl) (seed u) (pk u) c i
    refine ⟨y, hy, (fixed_outer ..).trans ?_, (fixed_outer ..).trans ?_⟩
    · rw [v, (k π h).2, hy]; exact PMF.pure_map ..
    · erw [w, hy]; exact PMF.pure_map ..
  · refine (forks _ _ _ (unread s e D) E _ hE).1 A |>.trans (le_trans (le_of_eq ?_) (((unique _ X s e).1 E _ hE).1.trans ((unique _ X s e).1 E _ hE).2))
    rw [Verifier.forks, Verifier.forks, pr_holding, pr_holding]; rfl
  · have main (A q d c) (h) := chosen _ _ _ (unread s e D) (rom X) _ T A ρ 1 q d c (tabled_rom X) h0 hT h
    simp only [Nat.cast_one, one_mul] at main
    exact ⟨fun A c h => by
      simpa using main A 0 0 c (((plays _ _ _ _ _ _ 1 0 0 c).2.2.2.2 A ((plays _ _ _ _ _ _ 1 0 0 c).2.2.1 A fun i => calls_fewer (fun _ _ => rfl) (h i))).1 ()),
      fun A q d c h => main _ q d c ((counting.1 _ _ _ _ A _ 1 q d c h).1 () _ _ (fun _ _ => rfl) fun _ _ => rfl)⟩
end Vrf.Hash.OneInput
