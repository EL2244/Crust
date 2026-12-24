import Vrf.Symmetric.Rows.Statement.EndingRows
import Vrf.Symmetric.Rows.Proof.QuantumKeys
import Vrf.Symmetric.Rows.Proof.Quantum
import Vrf.Symmetric.Rows.Proof.Rows
import Vrf.Vole.QuantumHide.Main
import Vrf.Vole.Endings.Running
import Vrf.Qrom.Witness.Trees
/-! # Rows on a running transcript, with each ending -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
theorem hides_plain {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T e C sa co} {F : Faker (hashed (R := R) (X := X) T e C sa co)}
    {more one ε} {μ : Ending X} (n : ∀ k t, μ ≠ .one k t) (h : μ.QHides F more one ε) : QHides F more one (ε F.stuck) :=
  (endPlainHides.1 _ _ _ _ _ _ _ _ _ _ _ _ μ (by cases μ <;> first | exact (n _ _ rfl).elim | nofun)).1 h
theorem sound_plain {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {Z V} {O : Ops R Z V} {E₀ ε} {D : R.Doom ε} {b} {μ : Ending X}
    (n : ∀ k t, μ ≠ .one k t) (h : μ.QSound O E₀ D b) : O.QSound E₀ D b :=
  ((endGames.1 _ _ _).2.2 μ _ _ _ _ _ _ _ (by cases μ <;> first | exact (n _ _ rfl).elim | nofun)).1 h
theorem rekeyed_complete {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {T e C sa co κ} {μ : Ending X} (n : ∀ k t, μ ≠ .one k t)
    {St W K : Type} {U : Vole.Outer R St W K} {say} {w : W → Bits S.Wit} (hw : ∀ s x, U.wit s x = pure (w x, say)) {M M' once once' ε}
    (h : (μ.system (hashed (R := R) (X := X) T e C sa (Coins.rekey κ co)) M' U once' 0).Complete Pt.law ε) :
    ({ (hashed T e C sa co).system M U once 0 with prove := fun s x => rekeyed κ (U.st s, say) (w x) } :
      Nizk.System U.rel _ _ _).Complete Pt.law ε := fun Q RQ E B q hB => by
  refine le_of_eq_of_le ?_ (h Q RQ E B q hB)
  refine Prog.Same.pr (.right _ fun x => .left (.via ?_ _) _) _
  have p (O : Ops R (Pt R X) Pt.Ans) : μ.prove O = O.prove ∧ μ.verify O = O.verify := by
    cases μ
    case one => exact (n _ _ rfl).elim
    all_goals exact ⟨rfl, rfl⟩
  simp only [Ending.system, p, hw]
  refine .trans ?_ (Prog.Same.left (Prog.Same.sample_pure (w x.2, say)
    fun y => (hashed T e C sa (Coins.rekey κ co)).prove (U.st x.1, y.2) y.1).symm _)
  exact .of_eq ((bind_map_left ..).trans (bind_congr fun π => by cases π <;> rfl))
theorem small_end (L : LeanForm) (μ e) : (L.runsAt μ e).Small := μ.small_running (S := L.S) e L.small
theorem endedRows : EndedRows := by
  intro G RG t R Γ C d c z co sa μ e y₀ E L D nz hx
  refine ⟨fun k κ ok hΓ => ?_, fun b o n ε ok hE hp hb => ?_, fun one ε ω η ρ ho hE ρ0 sp hq Y ν A q l h n ct s => ?_⟩
  · exact rekeyed_complete (fun _ _ k => nz (by rw [k])) (fun _ _ => rfl) (endRunComplete.1 (R.form Γ C d c z (co.rekey κ) sa) μ e _ _ _
      (Vole.Outer.fixed (S := L.S) L.R ((), fun _ _ => ())).hiding ((R.form Γ C d c z (co.rekey κ) sa).runFakerAt μ e) True 0 ok hΓ
      (C.graded hx.graded) (fun _ _ h _ hy => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h.1)
      ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩)
  · have tE := Proof.whole_tabled hE all
    have nn (k : ℕ) (e : Effort) : 0 ≤ e.work k / 2 ^ 128 := div_nonneg (work_nonneg _) (by positivity)
    rw [rom_eq]
    refine anyKey_of_firm (S := ((R.frame _).core ((L.runsAt μ e).system D.M (.fixed (S := L.S) L.R ((), fun _ _ => ())) co.once 0)).toVerifier)
      (Normal.tabled_beside tE _) (fun e' k A u l => ?_) _
    refine (R.toRow.wrong_le _ _ _ (Normal.tabled_beside tE _) (R.forces hx _ fun _ _ h => h)
      (fun _ _ => brief_verify (small_end L μ e) ..)
      (s := fun e => e.work (2 * nv L.S L.R) / 2 ^ 128) (nn _) (fun e' B u => ?_) e' k A u l).trans
      (add_le_add (by simp only [work_add, ← add_mul]; rfl) (hb.le (Quantum.Lifting.tabled_random ..) _ _ _ e' k A u l))
    have := (toSystem _ _ _ _ _ _ _ (L.runsAt μ e) D.M (.fixed (S := L.S) L.R ((), fun _ _ => ())) co.once 0 _ (weaker (failing L.R rfl)) _ G RG E all
      _ _ _ _ (flatSound L.S L.R C.flat _ C.boolean).1 tE (by
        rw [show Sum.elim Qrom.all Qrom.all = Qrom.all from funext fun | .inl _ | .inr _ => rfl]
        exact (told_has (R.frame _) _ u (R.toRow.stmt_free _ _)).counted)).1 _
      (sound_plain (fun _ _ k => nz (by rw [k])) ((leanEndQuantum.2.2.1 L μ b _ ok
        ⟨hp.field, rfl, card_chal (sets_pos _ hp.set) hp.lead hp.depth, hp.points, hp.exact.inj⟩
        (by rw [Form.Ground, Form.d, dm_eq hp.degree, mul_comm (2 ^ b)]; exact hp.ground) (card_fin _) (C.graded hx.graded) _ hp.set
        ⟨rfl, by simp [L], hp.depth⟩).1 e))
    simp only [Vole.work, work_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this ⊢
    exact this
  have f := hashedForms _ _ _ _ _ _ _ _ _ _ D.M (L.tells _ _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) y₀
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C hx ho _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  obtain ⟨a, b⟩ := outputs _ _ _ _ D E Pt.law f.1 hE Y ν ω η ρ ρ0 sp
  have := b _ A 1 1 q l h h n (f.2.2.2 one _ (hides_plain (fun _ _ k => nz (by rw [k])) hq)).1
    (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (ct k))
    (fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (ct k)) s
  simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul] at this
  have z : D.bad (Nizk.rom E Pt.law) = R.zero E := by
    rw [Told.bad, AsconVrf.rom_eq]; exact (pr_left ..).trans (congrArg (fun f => E.Pr (f <$> R.keygen)) (funext fun _ => propext not_not))
  exact ⟨a, z ▸ this⟩
end Vrf.Symmetric.Rows
