import Vrf.Hash.Clock.Proof.Many.Bridge
import Vrf.Hash.Clock.Proof.Numbers
/-! The theorem for n owners, and its two forms with numbers. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Common.Ahead Function Shape Vrf.Ahead Quantum
open scoped ENNReal
namespace Crowd
variable {s : Shape} {X Msg Pk Aux P : Type} {n : ℕ} {E : P ↪ X} {e : Fin n → Point s (Pk × Msg) ↪ X} {other : Calls X Aux}
  {pk : Aux × s.Roots → Pk} {L : Place (Fin n) s (Pk × Msg) P}
variable (other pk) in
/-- The game once the keys k are made. -/
def dealt (E : P ↪ X) (A : Thief (Owner e other pk)) (g : P → Node) (k : Fin n → s.Roots × State s) : ℝ≥0∞ :=
  mean (lawWith (Ahead.split E g) (each n fun _ => other) fun _ => none) fun p =>
    mean (lawWith (Ahead.split E g) ((A fun u => ((p.1 u, (k u).1), (k u).1)).serve (game (Owner e other pk)).host
      (fun u => ⟨((p.1 u, (k u).1), (k u).1), (k u).2, 0, [], False⟩) >>= fun r => (game _).last r.1 r.2) p.2) fun r => ind r.1
theorem deal (he : ∀ u p, e u p = E (L.put u p)) (A : Thief (Owner e other pk)) (g : P → Node) :
    (mean (lawWith (Ahead.split E g) ((game (Owner e other pk)).run A ()) fun _ => none) fun r => ind r.1) =
      mean (U (Fin n → Node)) fun x => dealt other pk E A g fun u => keygen (M := Id) (g ∘ L.put u) (x u) := by
  let K (u : Fin n) (x : Node) := keygen (M := Id) (g ∘ L.put u) x
  have k := every_split (Ahead.split E g) other (fun u => ((Owner e other pk u).game (Owner e other pk u).Wins).first ())
    (fun u x a => (((a, (K u x).1), (K u x).1), ⟨((a, (K u x).1), (K u x).1), (K u x).2, 0, [], False⟩)) fun u t φ => by
      rw [U_eq]
      refine (mean_lawWith_map ..).trans ?_
      simp only [mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample,
        sim_keygen (table E g) (table_oracle he u) _ _, mean_pure, mean_lawWith_pure, K]
      rfl
  rw [Code.run, mean_lawWith_seq, show (game (Owner e other pk)).first () = _ <$> every n _ from rfl]
  exact (mean_lawWith_map ..).trans (k ..)
theorem framed_eq (A : Thief (Owner e other pk)) :
    Prod.fst <$> (framed A).serve (relay E e other pk).answer (relay E e other pk).start = say .keys >>= fun r =>
      (each n fun _ => other).via (asks E) >>= fun p => Prod.fst <$> (rest (A fun u => ((p u, r u), r u))).serve
        (relay E e other pk).answer (some fun u => pk (p u, r u)) := by
  have : ∀ K : ((u : Fin n) → (Owner e other pk u).Pub) × Option (Fin n → Pk) → Down s (Pk × Msg) n P X (Bool × Option (Fin n → Pk)),
      Prod.fst <$> ((say .keys >>= fun r => (each n fun _ => other).via (asks E) >>= fun p =>
        pure (fun u => ((p u, r u), r u), some fun u => pk (p u, r u))) >>= K) = say .keys >>= fun r =>
      (each n fun _ => other).via (asks E) >>= fun p => Prod.fst <$> K (fun u => ((p u, r u), r u), some fun u => pk (p u, r u)) :=
    fun K => by simp only [_root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
  exact this fun r => (rest (A r.1)).serve (relay E e other pk).answer r.2
theorem dealt_le [Nonempty (Fin n)] (he : ∀ u p, e u p = E (L.put u p)) (off : Off E other) (A : Thief (Owner e other pk)) {g y}
    (h : ∀ u, Holds (g ∘ L.put u) (curry y u)) : (dealt other pk E A g fun u => (roots (curry y u), conc (curry y u) 0 (List.finRange _))) ≤
      value L ((relay E e other pk).run (framed A)) g y := by
  rw [value, Relay.run]
  refine le_trans ?_ (val_aside ..).ge
  rw [framed_eq]
  refine le_trans ?_ (le_of_eq (congrArg (Common.mean · _) (PMF.pure_bind _ _)).symm)
  refine le_trans ?_ ((mean_lawWith_seq _ _ ((each n fun _ => other).via (asks E)) _ _).trans (route_off _ _ g (off_each off) ..)).ge
  exact mean_mono _ fun p _ => follow he h _ _ _ fun u => ⟨rfl, rfl, rfl, rfl, .rfl, Abs.inv_start⟩
theorem forges_le [Finite Msg] [Finite Pk] [Finite P] (h0 : 0 < n) (hn : n ≤ 2 ^ 64) (he : ∀ u p, e u p = E (L.put u p)) (off : Off E other)
    (A : Thief (Owner e other pk)) (v : Gains) (hv : v.Bounds Sum.isLeft A) :
    forges (Owner e other pk) (rom X) A ≤ s.bound v + (n ^ 2 - 1) * s.clash := by
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  have k := core L (by simpa using hn)
    (rule (by positivity) (((hv 1 0).1 μ (by positivity)).1 _ _ _ _ (relay E e other pk) (relay_fits off _ (fun _ => rfl) fun _ => rfl)))
  have c : 0 ≤ s.clash := by unfold Shape.clash; positivity
  rw [Nat.card_fin] at k
  refine le_of_le_of_eq (Env.pr_le_ofReal _ (by positivity) (le_trans ?_ k)) (by unfold Shape.bound; ring)
  rw [← mean_ind_true, rom, early E]
  calc _ = mean (U (P → Node)) fun g => mean (U (Vals (Fin n) s)) fun N =>
        dealt other pk E A g fun u => keygen (M := Id) (g ∘ L.put u) (N (u, .seed (.ofNat _ 0))) :=
        mean_congr _ fun g _ => (deal he A g).trans (U_comp (pt := fun u => (u, Name.seed (.ofNat _ 0))) (fun _ _ e => (Prod.mk.inj e).1) _).symm
    _ ≤ _ := by
      rw [← U_sum]
      refine mean_mono _ fun H _ => ?_
      have hs := (sol_iff L H _).2 rfl
      have h : ∀ u, Holds ((H ∘ .inl) ∘ L.put u) (curry (sol L H) u) := fun u z p b =>
        (congrArg H (PT_inl.2 ⟨p, b, rfl⟩ : PT L (sol L H) (u, z) = _).symm).trans (congrFun hs (u, z))
      refine le_trans (le_of_eq (congrArg _ (funext fun u => ?_))) (dealt_le he off A h)
      rw [← (h u).keygen]; exact congrArg _ (congrFun hs (u, .seed (.ofNat _ 0)))
theorem off_all {α : Type} {p : Calls X α} (h : ∀ u, Off (e u) p) : Off (Embedding.subtype fun x => ∃ u q, e u q = x) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b fun u => h u b
  | ask x k ih =>
    have n : ∀ u, x ∉ Set.range (e u) := fun u m => by simpa [m] using (h u).1
    refine ⟨?_, fun r => (ih r fun u => ((h u).2 r).mono (Nat.sub_le ..)).mono (Nat.zero_le _)⟩
    dsimp only; rw [decide_eq_false]; · rfl
    rintro ⟨⟨_, u, q, rfl⟩, rfl⟩; exact n u ⟨q, rfl⟩
end Crowd
theorem manyFromRule : ManyFromRule := fun s n X Msg Pk Aux _ _ e other pk h0 hn sa off A v hv => by
  let L : Crowd.Place (Fin n) s (Pk × Msg) {x // ∃ u q, e u q = x} :=
    ⟨fun u q => ⟨e u q, u, q, rfl⟩, fun u u' p p' h => sa u u' p p' (congrArg Subtype.val h)⟩
  have : Finite {x // ∃ u q, e u q = x} := .of_surjective (uncurry L.put) fun ⟨_, u, q, h⟩ => ⟨(u, q), Subtype.ext h⟩
  exact Crowd.forges_le (L := L) h0 hn (fun _ _ => rfl) (Crowd.off_all off) A v hv
theorem clash_many (s : Shape) {n : ℕ} (h : n ≤ 2 ^ 36) : n ^ 2 * s.clash ≤ 1 / 2 ^ 128 := by
  have a : (2 : ℝ) ^ s.h ≤ 2 ^ 27 := pow_le_pow_right₀ one_le_two s.hg.2
  have b : (2 : ℝ) ^ (s.h - s.a) ≤ 2 ^ 27 := pow_le_pow_right₀ one_le_two ((Nat.sub_le ..).trans s.hg.2)
  have h : (n : ℝ) ≤ 2 ^ 36 := by exact_mod_cast h
  calc _ ≤ (2 ^ 36) ^ 2 * (((2 ^ 27) ^ 2 + (2 ^ 27) ^ 2) / 2 ^ 256 : ℝ) := by unfold Shape.clash; gcongr
    _ ≤ _ := by norm_num
theorem manyCounted : ManyCounted := fun s n X Msg Pk Aux _ _ e other pk h0 hn sa off A q hA => by
  have k := (Lifting.bothWays _ _ _ _ _ _ (manyFromRule s n X Msg Pk Aux e other pk h0 hn sa off)).1 A q hA
  replace k := k.trans_eq (show _ = (3 * q + s.checks + 2) / 2 ^ 128 + n ^ 2 * s.clash by rw [bound_counted]; ring)
  refine ⟨k, fun l => k.trans ((add_le_add_right (clash_many s l) _).trans ?_)⟩
  have := s.checks_ge
  rw [← add_div]; gcongr; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
theorem manySuperposed : ManySuperposed := fun s n X Msg Pk Aux _ _ e other pk h0 hn sa off A q d c hA => by
  have k := ((Lifting.bothWays _ _ _ _ _ _ (manyFromRule s n X Msg Pk Aux e other pk h0 hn sa off)).2 A q d c hA).1.trans
    ((add_le_add_left (bound_quantum s q d c) _).trans_eq (show _ = _ + n ^ 2 * s.clash by rw [add_assoc]; congr 1; ring))
  refine ⟨k, fun l l' => ?_⟩
  have n := s.checks_ge
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  refine (k.trans (add_le_add (div_le_div_of_nonneg_right (twenty s c l) (by positivity)) (clash_many s l'))).trans ?_
  rw [← add_div]; gcongr; nlinarith
theorem manyPointwise : ManyPointwise := by
  rintro Q Msg R n S (x | x) u h
  · exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · cases h
theorem manyNumbers : ManyNumbers := by
  refine ⟨fun g => ?_, fun g => ?_⟩ <;> simp only [Shape.clash, eights, singles] <;> norm_num
end Vrf.Hash.Clock
