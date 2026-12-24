import Vrf.Symmetric.Rows.Statement.NamedKeyed
import Vrf.Symmetric.Rows.Proof.RowsLift
import Vrf.Symmetric.Rows.Proof.QuantumFigures
import Vrf.Symmetric.Quantum.Proof.NamedKeyed
/-! # Rows whose hashes see names, with keyed coins -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Fintype
open Common hiding beside right
theorem keyedSecret : KeyedSecret := by
  intro G RG _ _ t R Γ C d c z co y₀ E one ε ω η ρ k hx ho hE ρ0 sp hk N L hq μ A q l h n ct s
  have f := hashedForms _ _ _ _ _ _ _ _ _ _ L.faker (L.tells (digests (S := L.S) _ _) _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) y₀
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C hx ho _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have u : N.Ok Pt.law k :=
    ⟨hashedSubjects_law, fun _ _ => plain_of (Frame.noDraw_swap ..) (Law.calls_map.2 (Hop.calls_add (p := R.point _ _) (m := 0) (hk ..) fun _ => trivial)),
      fun _ σ s w e => .of_eq (namedUnder_via L rfl Stmt.name σ _ s _ w e)⟩
  have o := namedOutputs _ _ _ _ _ E Pt.law f.1 hE N k _ μ ω η ρ u ρ0 sp
  have := o.2 _ A 1 1 q l h h n (f.2.2.2 one _ hq).1 (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k))
    (fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (ct k)) s
  simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul] at this
  have z : (R.told Γ C d c z co .hashed (digests (S := L.S) _ _) id rfl y₀).bad (Nizk.rom E Pt.law) = R.zero E := by
    rw [Told.bad, AsconVrf.rom_eq]
    simp only
    exact (pr_left ..).trans (congrArg (fun f => E.Pr (f <$> R.keygen)) (funext fun _ => propext not_not))
  exact ⟨o.1, z ▸ this⟩
theorem keyedLift : KeyedLift := by
  intro G RG _ _ t R Γ C d c z co y₀ o r w k hx ho ⟨_, hr, hw⟩ hk w1 N μ A q l h n ct s pk
  let E : Env G RG := .random fun g => .pure (Classical.arbitrary _)
  have hE : Quantum.Tabled E all := Quantum.Lifting.tabled_random ..
  let L := R.lean Γ C d c z co 0
  have f := hashedForms _ _ _ _ _ _ _ _ _ _ L.faker (L.tells (digests (S := L.S) _ _) _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) y₀
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C hx ho _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have rd (pk) : Law.Calls (Sum.elim o fun _ => false) ((R.frame (Pt.Ans (R := C.rel) (X := L.X))).read pk) r :=
    Nizk.calls_via_one (fun _ => by exact Hop.calls_call _ le_rfl) (hr pk)
  have cl (pk a x y) : Law.Calls o ((R.frame (Pt.Ans (R := C.rel) (X := L.X))).claim pk a x y) w :=
    Hop.calls_add (p := R.point _ _) (m := 0) (hw ..) fun _ => trivial
  have u : N.Ok Pt.law k :=
    ⟨hashedSubjects_law, fun _ _ => plain_of (Frame.noDraw_swap ..) (Law.calls_map.2 (Hop.calls_add (p := R.point _ _) (m := 0) (hk ..) fun _ => trivial)),
      fun _ σ s w e => .of_eq (namedUnder_via L rfl Stmt.name σ _ s _ w e)⟩
  have ok : (R.told Γ C d c z co .hashed (digests (S := L.S) _ _) id rfl y₀).Ok := f.1
  obtain ⟨s', v⟩ := holder_counts N.Γ _ _ N.prove μ A n s
  obtain ⟨s₂, v₂⟩ := ((namedValues _ _ _ _ _ E Pt.law ok hE N k (.pure pk) (.pure y₀) u).2 _).2 n s'
  have a := (v₂ 1 q l h).1 (v _ _ _ _ _ (fun _ => rfl) fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k))
  have b := (v₂ 1 q l h).2 o r (v _ _ _ _ _ (fun _ => rfl) fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k)) rd
    fun _ _ => Law.calls_mono (Law.calls_map.2 (Hop.calls_add (p := R.point _ _) (m := 0) (hw ..) fun _ => trivial)) w1
  have t₁ := tellerLifts _ _ _ _ _ E Pt.law ok hE _ 1 q l h n s₂
  have t₂ := (tellerLifts _ _ _ _ _ E Pt.law ok hE _ 1 q l (r + h) n s₂).2.2 o r w b rd cl (fun _ _ => trivial) pk
  exact ⟨t₁.1 pk, t₁.2.1 a pk, (show r + (1 + w) * n + (r + h) = 2 * r + (1 + w) * n + h by omega) ▸ t₂⟩
namespace QFig
theorem keyed_hides (F : LeanForm) {τ b d r κ} (v : Even F.G τ b) (t9 : 9 ≤ τ) (am : Ample b d) (f : F.Fine) (hH : card F.Head = 128)
    (hC : 2 ^ 128 ≤ card F.Com) (cv : F.z.covers) (hs : card F.z.Salt = 2 ^ 256) (hD : card F.z.D = 2 ^ 256) (hK : card F.z.Key = 2 ^ 256)
    (h₁ : F.z.counters = 2 ^ 32) (h₂ : F.z.num = 2 ^ (b - 64) / d) (h₃ : F.z.den = 2 ^ 64) (co : F.co = .keyed r κ) (sa : F.sa = .hashed)
    (mo : F.R.more = 0) : F.QHides (digests (S := F.S) _ _) id rfl true fun _ => keyedErr := by
  refine hides_mono F (leanSalted F 128 f cv (by rwa [hH])).2 fun W n W' w => ?_
  obtain ⟨f₁, f₂⟩ := leanSizes F hH (v.τ ▸ t9) (turns v) hs
  have r : √(W * F.spread 128) ≤ √(W / 2 ^ 252) := by rw [← mul_one_div]; gcongr
  have r' := many_le (n := n) (stuck_ground F (digests (S := F.S) _ _) id rfl am (chal v) h₁ h₂ h₃)
  have c₂ : F.co.load = 1 / 2 ^ 256 := by rw [co]; exact congrArg (1 / ·) (by exact_mod_cast hK)
  have c₃ : meet F.sa F.co n W' = 0 + W' ^ 2 / 2 ^ 256 := by
    rw [co, sa]; exact congrArg (_ + W' ^ 2 / ·) (by exact_mod_cast hs)
  have : (2 : ℝ) * (1 / 2 ^ 290) ≤ 1 / 2 ^ 128 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']; exact pow_le_pow_right₀ one_le_two (by omega)
  beta_reduce
  rw [salted, chained, keyedErr, hH, c₂, c₃, hD, mo, mul_one_div W, add_div, Nat.cast_pow, Nat.cast_ofNat]
  simp only [mul_div_assoc] at r' ⊢
  generalize (1 : ℝ) / 2 ^ 290 = u, (n : ℝ) / 2 ^ 700 = u', (n : ℝ) ^ 2 / 2 ^ 256 = u₂, W' ^ 2 / 2 ^ 256 = u₃ at *
  push_cast; linarith
theorem keyedHides : KeyedHides := by
  refine ⟨fun G RG x hx Γ hΓ t R C κ fs ex => ?_, fun W n W' a b c d => ?_⟩
  · intro L
    obtain ⟨p, am, t9, c⟩ : (x.1, x.2.1) ∈ pairs ∧ Ample x.2.1 x.2.2.2 ∧ 9 ≤ x.1 ∧ 128 ≤ 8 * x.2.2.1 := by clear * - hx; revert x; decide +kernel
    have v := even p hΓ
    clear hΓ
    have fin : Finite (Pt (S := L.S) L.R L.X) := @Quantum.Witness.finite_pt L.S L.R L.X fs _ _ _ (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) _ _ _ _
    exact keyed_hides L v t9 am ⟨v.exact, Circuit.graded _ ex.graded, fin, trivial⟩ (card_fin _)
      (by rw [Real.card_bits]; exact Nat.pow_le_pow_right two_pos c) rfl card_dg card_dg card_dg rfl rfl rfl rfl rfl rfl
  · have e := fresh_small a b c d
    have r := (roots c).2.2
    have p : (0 : ℝ) ≤ 2 * n ^ 2 / 2 ^ 256 := by positivity
    have s : (1 : ℝ) / 2 ^ 14 + 1 / 2 ^ 40 + 1 / 2 ^ 78 ≤ 1 / 2 ^ 13 := by norm_num
    rw [freshErr] at e; rw [keyedErr]
    generalize 2 * n / 2 ^ 700 = u at *
    linarith
end QFig
end Vrf.Symmetric.Rows
