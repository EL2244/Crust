import Vrf.Hash.SelfSalt.Proof.Family
import Vrf.Hash.SelfSalt.Proof.Correct
import Vrf.Hash.SelfSalt.Proof.Unique
import Vrf.Hash.Secrecy.Proof.Base
import Vrf.Core.Proof.Delta
/-! The layout describes the honest owners, which gives secrecy. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core Vrf.Hash.Bias Vrf.Hash.Delay
variable {X Msg : Type} {w n N : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X)

theorem fixed_each_map {α β : Type} {g : X → Node} {f : Code X α} {p : PMF β} {K : β → α} (h : fixed g f = p.map K) (n : ℕ) :
    fixed g (each n fun _ => f) = (each n fun _ => p).map fun t i => K (t i) := by
  induction n with
  | zero => exact ((PMF.pure_map ..).trans (congrArg _ (Subsingleton.elim ..))).symm
  | succ n ih =>
    refine ext_mean fun φ => ?_
    simp only [each, fixed_seq, fixed_pure, h, ih, mean_bind, mean_map, mean_pure, mean_bind', mean_pure']
    refine mean_congr _ fun a _ => mean_congr _ fun t _ => congrArg φ (funext fun i => ?_)
    exact Fin.cases rfl (fun _ => rfl) i
/-- The key and the chain from a salt and the last two values. -/
def made (g : X → Node) (N : ℕ) (t : Half × Str w × Str w) : Key w × List (Str w) :=
  let c : List (Str w) := fill (M := Id) (at_ e g t.1) 0 (N + 1) t.2.1 t.2.2; (⟨t.1, c.getD 0 0, c.getD 1 0⟩, c)
theorem fixed_keygen (g N) : fixed g (keygen e N) = (unif _).map (made e g N) := ext_mean fun φ => by
  simp only [keygen, chain, fixed_seq, fixed_sample, fixed_fill (fixed_step e g _), fixed_pure, mean_bind, mean_pure, mean_map,
    mean_unif_prod]; rfl
def seeds (w n N : ℕ) [Fact (w ≤ 32)] : (Name n N → Node) →+ (Fin n → Half × Str w × Str w) :=
  ⟨⟨fun s i => (cw (s (i, none)), val w s i (N + 1), val w s i (N + 2)), rfl⟩, fun _ _ => rfl⟩
theorem seeds_onto : Function.Surjective (seeds w n N) := fun t => by
  choose a ha using fun i => cut_onto (t i).1
  choose b hb using fun i => cut_onto (t i).2.1
  choose c hc using fun i => cut_onto (t i).2.2
  refine ⟨fun z => if z.2 = none then a z.1 else if z.place = N + 1 then b z.1 else c z.1, funext fun i => ?_⟩
  have x := place_at (N := N) i (s := N + 1) (by omega); have y := place_at (N := N) i (s := N + 2) (by omega)
  refine Prod.ext (ha i) (Prod.ext ?_ ?_)
  · exact (congrArg cw (if_pos x)).trans (hb i)
  · exact (congrArg cw (if_neg (by rw [y]; omega))).trans (hc i)
theorem getD_vals (v : Name n N → Node) (i) {s} (h : s < N + 3) : ((List.range (N + 3)).map (val w v i)).getD s 0 = val w v i s := by
  simp [h]
theorem made_eq {g s v} (h : (family e n N).Solves g s v) (i) :
    made e g N (seeds w n N s i) = (keyOf v i, (List.range (N + 3)).map (val w v i)) := by
  have free (c) (k : ¬ (family e n N).hashed c) : v c = s c := (h c).trans (if_neg k)
  have a : v (i, none) = s (i, none) := free _ fun k => k.1 rfl
  have b (t) (l : N < t) (l' : t < N + 3) : val w s i t = val w v i t :=
    congrArg cw (free _ fun k => by have := k.2; rw [place_at i l'] at this; omega).symm
  have c : fill (M := Id) (at_ e g (cw (s (i, none)))) 0 (N + 1) (val w s i (N + 1)) (val w s i (N + 2)) =
      (List.range (N + 3)).map (val w v i) := by
    rw [b _ (by omega) (by omega), b _ (by omega) (by omega), List.range_eq_range', ← a]
    have := fill_honest (f := at_ e g (cw (v (i, none)))) (x := val w v i) (n := N + 1) (fun t l => ?_) 0 (N + 1) (by omega)
    · simpa only [Nat.zero_add] using this
    have p := place_at (N := N) i (s := t) (by omega)
    have := (h (.at N i t)).trans (if_pos ⟨by simp [Name.at], by omega⟩)
    simp only [family, p] at this
    exact (congrArg cw this).symm
  refine (congrArg (fun c : List (Str w) => ((⟨cw (s (i, none)), c.getD 0 0, c.getD 1 0⟩ : Key w), c)) c).trans ?_
  rw [getD_vals v i (by omega), getD_vals v i (by omega), ← a]; rfl
theorem known_le {l : List ((Fin n × Fin (N + 1)) × Bool)} {c} (h : (family e n N).Known ((layout e n N).shown l) c) :
    c.place ≤ 1 ∨ ∃ t, ((c.1, t), true) ∈ l ∧ c.place ≤ t + 2 := by
  induction h with
  | pub h => exact .inl h
  | shown h =>
    obtain ⟨a, m, rfl | rfl⟩ := h <;> refine .inr ⟨a.2, m, ?_⟩ <;> rw [place_at _ (by omega)] <;> omega
  | @hash c h _ ih =>
    have := ih _ (.inr (.inr rfl))
    rw [place_at _ (by have := h.2; omega)] at this
    rcases this with k | ⟨t, m, k⟩
    · omega
    · exact .inr ⟨t, m, by omega⟩
theorem layout_fits : (layout e n N).Fits where
  start g sol h := by
    show fixed g (_ <$> each n fun _ => keygen e N) = _
    rw [Bias.fixed_map, fixed_each_map (fixed_keygen e g N), ← unif_pi, ← unif_map_hom _ (seeds_onto (w := w) (n := n) (N := N)),
      PMF.map_comp, PMF.map_comp]
    refine congrArg₂ PMF.map (funext fun s => ?_) (congrArg (fun k => @unif _ k _) (Subsingleton.elim ..))
    simp only [Function.comp, made_eq e (h s)]; rfl
  output g s v l c _ := by
    exact congrArg (fun x => PMF.pure (some (g (e (.output (keyOf v c.1) (ix (c.2.1 + 1)) x c.2.2))))) (getD_vals v c.1 (by omega))
  act g s v l a _ := by
    exact congrArg₂ (fun x y => PMF.pure ((x, y), (layout e n N).state v l)) (getD_vals v a.1 (by omega)) (getD_vals v a.1 (by omega))
  pub v v' h := funext fun i => by
    show keyOf v i = keyOf v' i
    simp only [keyOf, val]
    rw [h _ (.pub (Nat.zero_le 1)), h _ (.pub ((place_at i (by omega)).trans_le (Nat.zero_le 1))),
      h _ (.pub (place_at i (by omega)).le)]
  ans l a v v' h := by
    exact congrArg₂ (fun x y => (cw x, cw y)) (h _ (.shown ⟨a, .head _, .inl rfl⟩)) (h _ (.shown ⟨a, .head _, .inr rfl⟩))
  none := by ext; simp [layout]
  grows l a c := fun ⟨b, m, k⟩ => ⟨b, .tail _ m, k⟩
  opens l c h := by
    have := known_le e (h _ (.inr (.inr (.inr rfl))))
    rw [place_at _ (by omega)] at this
    rcases this with k | ⟨t, m, k⟩
    · omega
    · exact ⟨l, List.suffix_refl l, t, m, by omega⟩
theorem secret : Secret := by
  obtain ⟨p, s, -⟩ := simulates
  intro w _ X Msg e n N hN
  have k := (s X _ Node _ (layout e n N) _ _ (family_ok e hN) (layout_fits e)).2
  refine ⟨Secrecy.secret_of Core.Proof.deltaHides _ (family_ok e hN) (layout_fits e), fun A q h => by simpa using k A 0 0 q ((p _ _ _ _ _).1 A q h), fun A q d h c => ?_⟩
  have := k A.shadow q d h ((p _ _ _ _ _).2 A q d h c)
  rwa [mul_comm (q : ℝ)] at this
end Vrf.Hash.SelfSalt
