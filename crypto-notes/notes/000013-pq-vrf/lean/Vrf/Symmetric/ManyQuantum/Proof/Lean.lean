import Vrf.Symmetric.ManyQuantum.Proof.Root
/-! # The slim proof with derived coins shows its salts late -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {G α : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
theorem late_form (D : AnewStep) [Fintype (Pt R X)] [Fintype R.St] {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {t : X.Tops ≃ T.Tops}
    {sa co} {H : Paths T} {path ε} {F : Faker (hashed T t (digests R X) sa co)} (eF : F = hashedFaker id rfl H.short H.opening path)
    (A : (hashed T t (digests R X) sa co).Tells F) {r : X.Sent} (ok : H.Ok ε) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    (wh : (digestKit t sa co H path (eF ▸ A)).Whole) (hc : co = .derived r) (hs : sa = .hashed) {wit : Wits R RG} (hw : wit.Valid)
    {q d h n : ℕ} {M : ℝ} (h0 : 0 < M) (h1 : M ≤ card X.Salt) (h2 : M ≤ card X.D) (side : Table RG) :
    let O := hashed T t (digests R X) sa co; let J : ℝ := 4 * R.more + 14
    ∃ (Ω : Type) (ω : PMF Ω) (ans : Prop → Ω → List R.St → Table (Ask.Reply (S := R.St) (W := Unit) RG Pt.Ans (Proof O))),
      let won b (p : Asker RG Pt.Ans R.St Unit (Proof O) Prop) := mean ω fun o =>
        mean (lawWith (fun c L => PMF.pure (ans b o L c, notedAfter c L)) p []) fun r => ind r.1
      (∀ b o L g, ans b o L (.other g) = side g) ∧ (∀ p, fixed side (aside Pt.law (p.via (proving wit O.prove))) True = won True p) ∧
      (∀ o L c, (¬ ∃ s, c = .hash (.salt s r) ∧ (val side (wit s)).isSome ∧ s ∉ L) → ans True o L c = ans False o L c) ∧
      ∀ p, Vole.Plays 1 q d h n p → √(won False p).toReal ≤ √((fixed side (aside Pt.law ((resalted (hashedTells F A) r p).via wit.answer)) True).toReal +
        (J * (h * n / M + n ^ 2 / M) + 2 * n * F.stuck)) + 2 * J * √(q * d * n / M) := by
  subst eF
  intro O J
  let κ := digestKit t sa co H path A
  let w0 : Kit.Wit0 R := fun s => val side (wit s)
  have nd (b c L) : NoDraw (κ.late side w0 r b c L) := by
    rcases c with _ | z | s
    · trivial
    · cases z <;> first | exact fun _ => trivial | (simp only [Kit.late, Kit.saltAns]; split <;> exact fun _ => trivial)
    · simp only [Kit.late]
      cases w0 s with
      | none => trivial
      | some y =>
        refine fun σ => noDraw_via (fun _ => noDraw_call _) (noDraw_bind ?_ fun _ => Kit.noDraw_rest ok ..)
        unfold Kit.O hashed; rw [show κ.co = _ from hc]; exact fun _ => trivial
  refine ⟨Tab X R × (R.St → X.Salt), (pi Pt.law).bind fun g => (pi fun _ => unif X.Salt).map (g, ·),
    fun b o L c => val (Math.join o.1 o.2) (κ.late side w0 r b c L), ?_⟩
  intro won
  have top (b p) : won b p ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..
  have e (b p) : hostedPr (κ.late side w0 r b) Pt.law (fun _ => unif X.Salt) p = (won b p).toReal := by
    rw [hostedPr, Env.Pr, Env.law_random, Tape.lazy_eq_pi, ← mean_ind_true, mean_bind]
    simp only [won, mean_bind, mean_map]
    refine congrArg _ (congrArg _ (funext fun g => ?_))
    rw [Math.fixed_aside, Env.law_random, Tape.lazy_eq_pi, mean_bind]
    refine congrArg _ (funext fun Y => ?_)
    rw [Math.fixed_fill, fixed_map, Late.fixed_serve, mean_map]
    simp only [lower, fixed_map, fixed_eq_val _ (nd ..), PMF.pure_map]
  refine ⟨fun _ _ _ _ => rfl, fun p => ?_, fun o L c u => congrArg _ (κ.late_same side w0 r L c u), fun p hp => ?_⟩
  · rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (top True p), ← e, Kit.late_true (κ := κ) side ok hc hs wit hw, ← pr_side, Math.fixed_pr]; rfl
  · rw [← e, ← Math.fixed_pr]; exact (derived_step (ζ := .plain) D trivial ok hS hR wh hc hw h0 h1 h2 side p hp).2
section
variable {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}
  {F : Faker (hashed T e C sa co)} (A : (hashed T e C sa co).Tells F) (r : X.Sent)
theorem anew_query (l x) {a o m : Probe G (Pt R X) R.St (Bits S.Label) → Bool} (h₁ : ∀ z, a (.hash z) ∧ o (.hash z) = false)
    (h₂ : ∀ s δ, a (.test s δ) ∧ m (.test s δ) = false) : Reads a o (Prod.fst <$> anewHost (RG := RG) A r (.hash x) l) 1 ∧
    Law.Calls m (Prod.fst <$> anewHost (RG := RG) A r (.hash x) l) 1 := by
  have u : Reads a o (A.query (RG := RG) (l.map fun y => (y.1, y.2.2)) x) 1 ∧ Law.Calls m (A.query (RG := RG) (l.map fun y => (y.1, y.2.2)) x) 1 := by
    unfold Ops.Tells.query
    split
    · exact ⟨trivial, trivial⟩
    split
    · exact ⟨⟨(h₁ _).1, Bool.toNat_le _, fun _ => trivial⟩, Bool.toNat_le _, fun _ => trivial⟩
    rename_i y δ _
    refine ⟨⟨(h₂ ..).1, Bool.toNat_le _, fun w => ?_⟩, Bool.toNat_le _, fun w => ?_⟩ <;> dsimp only [Prog.bind] <;> cases w.bind (A.tell y · x)
    exacts [⟨(h₁ _).1, by simp [(h₁ _).2], fun _ => trivial⟩, trivial, ⟨by simpa [(h₂ ..).2] using Bool.toNat_le _, fun _ => trivial⟩, trivial]
  cases x with
  | salt s r' =>
    dsimp only [anewHost]
    cases List.find? _ l
    exacts [⟨⟨(h₁ _).1, Bool.toNat_le _, fun _ => trivial⟩, Bool.toNat_le _, fun _ => trivial⟩, ⟨trivial, trivial⟩]
  | _ => exact ⟨(u.1.map _).map _, lawCalls_map _ (lawCalls_map _ u.2)⟩
theorem anew_prove (s l) {o : Probe G (Pt R X) R.St (Bits S.Label) → Bool} (h₁ : ∀ z, o (.hash z) = false) (h₂ : o (.said s) = false) :
    Law.Calls o (anewHost (RG := RG) A r (.prove s ()) l) 0 := by
  unfold anewHost; dsimp only
  split
  · trivial
  refine ⟨by simp [h₂], fun | none => trivial | some _ => fun σ _ => ?_⟩
  exact lawCalls_mono (lawCalls_bind (a := 0) (b := 0) (p := Prog.via _ (Ops.keepAt ..))
    (calls_via_zero (fun _ => by exact ⟨by simp [h₁], fun _ => trivial⟩) _) fun _ => by trivial) (Nat.zero_le _)
theorem anew_keeps (P : R.St → Prop) (s l) (i : ∀ y ∈ l, ∀ m ∈ y.2.2, P m.x.1) (h : P s) : Leaves (∀ y ∈ ·.2, ∀ m ∈ y.2.2, P m.x.1) (anewHost (RG := RG) A r (.prove s ()) l) := by
  unfold anewHost; dsimp only
  split
  · exact i
  have k (say σ) : Leaves (∀ m ∈ ·, P m.x.1) ((hashed T e C sa co).keepAt F (s, say) r σ) := fun plan => by
    dsimp only [Prog.bind]
    split
    · intro o d left
      refine Hop.leaves_bind (p := Trees.regrow ..) (Hop.leaves_true _) fun
        | some _, _ => Hop.leaves_bind (p := Ops.look ..) (Hop.leaves_true _) fun _ _ _ hm => by cases hm; exact h
        | none, _ => nofun
    · exact nofun
  exact fun | none => i | some _ => fun σ => Hop.leaves_bind (p := Prog.via _ (Ops.keepAt ..)) (Nizk.leaves_via (k _ σ) _) fun _ u => List.forall_mem_cons.2 ⟨u, i⟩
theorem anew_tests (P : R.St → Prop) (l x) (i : ∀ y ∈ l, ∀ m ∈ y.2.2, P m.x.1) {o : Probe G (Pt R X) R.St (Bits S.Label) → Bool} (h₁ : ∀ z, o (.hash z) = false)
    (h₂ : ∀ s δ, P s → o (.test s δ) = false) : Law.Calls o (Prod.fst <$> anewHost (RG := RG) A r (.hash x) l) 0 := by
  have a : Law.Calls o (A.query (RG := RG) (l.map fun y => (y.1, y.2.2)) x) 0 := by
    unfold Ops.Tells.query
    split
    · trivial
    split
    · exact ⟨by simp [h₁], fun _ => trivial⟩
    next y δ e =>
    obtain ⟨u, hu, e⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨u₂, h₃, rfl⟩ := List.mem_map.1 hu
    have : P y.x.1 := by
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨_, u, _, -, e⟩ := e
      cases e; exact i _ h₃ _ u
    refine ⟨by simp [h₂ _ _ this], fun w => ?_⟩
    dsimp only [Prog.bind]; cases w.bind (A.tell y · x)
    exacts [⟨by simp [h₁], fun _ => trivial⟩, trivial]
  cases x with
  | salt s r' =>
    dsimp only [anewHost]
    cases List.find? _ l
    exacts [⟨by simp [h₁], fun _ => trivial⟩, trivial]
  | _ => exact lawCalls_map _ (lawCalls_map _ a)
end
end Vrf.Vole
namespace Vrf.Symmetric.AsconVrf.Many
open Classical Common Vole Qrom Fintype
open Vrf.Core hiding Played
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (r : z.Sent)
theorem anew_run {α : Type} (p : (whole In G c z (.derived r)).Asking α) : (anew In G c z r).run p =
    resalted (hashedTells (lean In G c z (.derived r) 0).faker ((lean In G c z (.derived r) 0).tells _ _)) r p := by
  refine congrArg (fun h => Prod.fst <$> p.serve h []) (funext₂ fun x l => ?_)
  rcases x with _ | x | _
  · rfl
  · cases x <;> simp only [Told.Mimic.host, anewHost, Functor.map_map]
  · rfl
abbrev teller := hashedTells (lean In G c z (.derived r) 0).faker ((lean In G c z (.derived r) 0).tells _ _)
theorem anew_ok : (anew In G c z r).Ok := ⟨fun l x => anew_query (S := (lean In G c z (.derived r) 0).S) (teller In G c z r) r l x (fun _ => ⟨rfl, rfl⟩) fun _ _ => ⟨rfl, rfl⟩,
  fun s l => anew_prove (S := (lean In G c z (.derived r) 0).S) (teller In G c z r) r s l (fun _ => rfl) (by simp)⟩
def anew_tidy (P) : (anew In G c z r).Tidy P := ⟨(∀ y ∈ ·, ∀ m ∈ y.2.2, P m.x.1), nofun, 
  fun s l => anew_keeps (S := (lean In G c z (.derived r) 0).S) (teller In G c z r) r P s l,
  fun l x i => anew_tests (S := (lean In G c z (.derived r) 0).S) (teller In G c z r) r P l x i (fun _ => rfl) fun _ _ h => by simp [h]⟩
theorem salts : (named In G c z (.derived r)).Salts (saltOf In G c z r) := by
  rintro x a a' s h e
  cases x with
  | salt t r' => cases h; simp only [named, hashedSubjects, saltOf] at e ⊢; split at e <;> cases e; next u => exact ⟨rfl, if_pos u⟩
  | coins t => cases t <;> cases e
  | first t => cases t <;> cases e
  | _ => cases e
theorem late (D : AnewStep) (P : DerivedPaths) (hG : G.Exact) (fin : Finite (Pt (S := (lean In G c z (.derived r) 0).S) (rel In G.K) (lean In G c z (.derived r) 0).X))
    {M : ℝ} (h0 : 0 < M) (h1 : M ≤ card z.Salt) (h2 : M ≤ card z.D) (q d h n γ wit) (κ : St In → z.Key) (hw : wit.Valid) :
    Nonempty (Told.Late (anew In G c z r) Pt.law (saltOf In G c z r) γ wit (fun y => (whole In G c z (.derived r)).prover (κ y.1) y) q d h n
      (28 * √(q * d * n / M)) (14 * (h * n / M + n ^ 2 / M) + 2 * n * (lean In G c z (.derived r) 0).faker.stuck)) := by
  let L := lean In G c z (.derived r) 0
  have := Fintype.ofFinite (Pt (S := L.S) L.R L.X)
  have : Fintype L.R.St := @Fintype.ofFinite _ (.of_injective (fun s => Pt.salt (X := L.X) s r) fun _ _ e => by injection e)
  obtain ⟨H, path, e, ok, wh⟩ := P L .plain trivial r hG rfl
  obtain ⟨Ω, ω, ans, a₁, a₂, a₃, a₄⟩ := late_form (S := L.S) (q := q) (d := d) (h := h) (n := n) D e _ ok hG (constraints In G.K).2.1 wh rfl rfl hw h0 h1 h2 γ
  refine ⟨Ω, ω, ans, a₁, fun p => .trans ?_ (a₂ p), fun o l x u => a₃ o l x fun ⟨s, b, v⟩ => u ⟨_, s, b, if_pos rfl, v⟩, fun p hp => ?_⟩
  · refine congrArg (fun f => fixed γ (aside _ (p.via (proving wit f))) True) (funext₂ fun y w => ?_)
    exact (congrArg (· <$> _) (funext fun _ => Option.map_id')).trans (id_map _)
  · have := a₄ p hp
    rw [anew_run]
    simp only [show (L.R.more : ℝ) = 0 from Nat.cast_zero, mul_zero, zero_add, show (2 : ℝ) * 14 = 28 by norm_num] at this
    exact this
end Vrf.Symmetric.AsconVrf.Many
