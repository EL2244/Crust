import Vrf.Transparency.Cipher.Statement.Numbered
import Vrf.Transparency.Cipher.Main
import Vrf.Transparency.Cipher.Proof.Layouts
/-! Numbers in the place of a store. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Common.Subgaussian Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Ctr
open Common.Prog (Same)
open scoped ENNReal
namespace Ctr
variable {G S W Z P K N τ α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} [Fintype N] [Nonempty N]
def numb : (c : Ask G Z S Unit) → Asker RG V (S × N) Unit P (c.Reply RG V (N × P))
  | .other g => call (R := Ask.Reply RG V P) (.other g)
  | .hash z => call (R := Ask.Reply RG V P) (.hash z)
  | .prove s u => sample (unif N) >>= fun ν => Option.map (ν, ·) <$> call (R := Ask.Reply RG V P) (.prove (s, ν) u)
theorem hit_le (s : S) (c : List ((S × N) × Option P)) :
    mean (unif N) (fun ν => ind (∃ y ∈ c, y.1 = (s, ν))) ≤ c.length * (card N : ℝ≥0∞)⁻¹ := by
  induction c with
  | nil => simp
  | cons y c ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine (mean_ind_or_le ..).trans ((add_le_add ((mean_ind_mono _ fun ν _ e => ?_).trans ((mean_ind_eq _ y.1.2).trans (unif_apply _)).le) ih).trans_eq (add_comm ..))
    rw [e]
theorem meet (h : (c : Ask G Z (S × N) Unit) → τ → PMF (c.Reply RG V P × τ)) (φ : α → ℝ≥0∞) (h1 : ∀ a, φ a ≤ 1)
    (p : Asker RG V S Unit (N × P) α) {n} (hp : Law.Calls prv p n) (c) (t : τ) :
    let a := mean (lawWith h (p.via numb) t) fun r => φ r.1
    let b := mean (lawWith h ((p.via numb).serve remember c) t) fun r => φ r.1.1
    let e : ℝ≥0∞ := (c.length * n + n.choose 2 : ℕ) * (card N : ℝ≥0∞)⁻¹
    a ≤ b + e ∧ b ≤ a + e := by
  have both {β} (l : PMF β) {f g : β → ℝ≥0∞} {e} (k : ∀ x ∈ l.support, f x ≤ g x + e ∧ g x ≤ f x + e) :
      mean l f ≤ mean l g + e ∧ mean l g ≤ mean l f + e := by
    rw [← mean_add_const, ← mean_add_const]; exact ⟨mean_mono _ fun x hx => (k x hx).1, mean_mono _ fun x hx => (k x hx).2⟩
  induction p generalizing n c t with
  | ret a =>
    have e : mean (lawWith h ((Prog.ret a).via numb) t) (fun r => φ r.1) = mean (lawWith h (((Prog.ret a).via numb).serve remember c) t) fun r => φ r.1.1 :=
      (mean_pure (a, t) _).trans (mean_pure ((a, c), t) fun r => φ r.1.1).symm
    exact ⟨le_add_right e.le, le_add_right e.ge⟩
  | draw l k ih =>
    refine (congrArg₂ (fun a b => a ≤ b + _ ∧ b ≤ a + _) (mean_bind ..) (mean_bind ..)).mpr (both l fun x hx => ih x (hp x hx) c t)
  | ask x k ih =>
    rcases x with g | z | s
    · refine (congrArg₂ (fun a b => a ≤ b + _ ∧ b ≤ a + _) (mean_bind ..) (mean_bind ..)).mpr (both _ fun x _ => ih x.1 (hp.2 _) c x.2)
    · refine (congrArg₂ (fun a b => a ≤ b + _ ∧ b ≤ a + _) (mean_bind ..) (mean_bind ..)).mpr (both _ fun x _ => ih x.1 (hp.2 _) c x.2)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp.1
    intro a b e
    let f (ν : N) := mean (h (.prove (s, ν) ()) t) fun x => mean (lawWith h ((k (x.1.map (ν, ·))).via numb) x.2) fun r => φ r.1
    let g (ν : N) := mean (lawWith h (remember (.prove (s, ν) ()) c >>= fun x => ((k (x.1.map (ν, ·))).via numb).serve remember x.2) t) fun r => φ r.1.1
    have ea : a = mean (unif N) f := by
      simp only [a, f, Prog.ask_eq, via_bind, via_call, numb, LawfulMonad.bind_assoc, lawWith_sample_seq, mean_bind, bind_map_left]
      exact congrArg _ (funext fun ν => mean_bind ..)
    have eb : b = mean (unif N) g := by
      simp only [b, g, Prog.ask_eq, via_bind, via_call, numb, LawfulMonad.bind_assoc, serve_seq, serve_sample, serve_call, bind_map_left,
        lawWith_sample_seq, mean_bind]
    let e' : ℝ≥0∞ := ((c.length + 1) * n + n.choose 2 : ℕ) * (card N : ℝ≥0∞)⁻¹
    have step (ν) : f ν ≤ g ν + (ind (∃ y ∈ c, y.1 = (s, ν)) + e') ∧ g ν ≤ f ν + (ind (∃ y ∈ c, y.1 = (s, ν)) + e') := by
      by_cases m : ∃ y ∈ c, y.1 = (s, ν)
      · rw [ind_pos m]
        exact ⟨(mean_le_one _ fun _ => mean_le_one _ fun _ => h1 _).trans (le_add_left le_self_add),
          (mean_le_one _ fun _ => h1 _).trans (le_add_left le_self_add)⟩
      · have eg : g ν = mean (h (.prove (s, ν) ()) t) fun x => mean (lawWith h (((k (x.1.map (ν, ·))).via numb).serve remember (((s, ν), x.1) :: c)) x.2)
            fun r => φ r.1.1 := by
          simp only [g, Vole.remember]
          rw [List.find?_eq_none.2 fun y hy e => m ⟨y, hy, by simpa using e⟩, Option.elim_none, bind_map_left]; exact mean_bind ..
        rw [ind_neg m, zero_add, eg]
        exact both _ fun x _ => ih _ (hp.2 _) (((s, ν), x.1) :: c) x.2
    have tot : mean (unif N) (fun ν => ind (∃ y ∈ c, y.1 = (s, ν)) + e') ≤ e := by
      rw [mean_add_const]
      refine (add_le_add (hit_le s c) le_rfl).trans_eq ?_
      simp only [e, e', ← add_mul]; congr 1; norm_cast
      show _ = c.length * (n + 1) + (n + 1).choose 2
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; ring
    rw [ea, eb]
    exact ⟨(mean_mono _ fun ν _ => (step ν).1).trans ((mean_add ..).trans_le (add_le_add le_rfl tot)),
      (mean_mono _ fun ν _ => (step ν).2).trans ((mean_add ..).trans_le (add_le_add le_rfl tot))⟩
theorem meet_env (E : Env (Ask G Z (S × N) Unit) (Ask.Reply RG V P)) (p : Asker RG V S Unit (N × P) Prop) {n} (hp : Law.Calls prv p n) :
    |E.Pr (p.via numb) - E.Pr (kept true (p.via numb))| ≤ n ^ 2 / 2 / card N := by
  rw [pr_mean, pr_mean]
  have N0 : (card N : ℝ≥0∞) ≠ 0 := by simp
  have m (t) := meet E.answer ind (fun _ => ind_le_one _) p hp [] t
  simp only [List.length_nil, zero_mul, zero_add] at m
  have f (p : PMF Prop) : mean p ind ≠ ⊤ := mean_ind_ne_top _ id
  refine (Late.abs_le_of (e := n.choose 2 * (card N : ℝ≥0∞)⁻¹) (f _) (f _) (by finiteness) ?_ ?_).trans ?_
  · rw [Env.mean_law, Env.mean_law, ← mean_add_const]
    exact mean_mono _ fun t _ => (m t).1.trans (add_le_add (mean_lawWith_map E.answer (fun r => ind r.1) Prod.fst _ t).ge le_rfl)
  · rw [Env.mean_law, Env.mean_law, ← mean_add_const]
    exact mean_mono _ fun t _ => (mean_lawWith_map ..).trans_le (m t).2
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((choose_le_div n 2).trans_eq (by norm_num)) (Nat.cast_nonneg _)
end Ctr
theorem numbers : Numbers := fun S W Z P K N V _ rel _ _ Γ T E₀ => by
  refine ⟨fun ε H G RG E a B q d h t c => ?_, fun ε H keep G RG E wit B q d h n st v pl => ?_, fun np nv ns l =>
    ⟨fun _ _ => l.plain .., fun _ _ _ _ => lawCalls_map _ (l.prove ..), fun _ _ => l.verify .., fun _ _ _ _ => lawCalls_map _ (l.simulate ..)⟩,
    fun G RG E B => ?_⟩
  · refine le_of_eq_of_le ?_ (H G RG E a _ q d h t (c.map fun x => ((x.1, x.2.1), x.2.2)))
    simp only [System.sound, bind_map_left]; rfl
  · have : ∀ x, Nonempty (RG x) := fun x => ⟨(E.answer x E.start.support_nonempty.some).support_nonempty.some.1⟩
    have pk := Ctr.plays_kept pl keep
    generalize kept keep B = B at pk ⊢
    have pl' : Vole.Plays 1 q d (h + n * 0) n (B.via (numb (P := P))) := by
      rw [via_eq]
      refine Ctr.plays_serve (host := fun x u => (·, u) <$> numb x) pk (fun c u o => ⟨_, ?_, rfl⟩)
        (fun s u => ⟨fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩) _
      rcases c with x | c | s
      exacts [reads_call _ rfl, reads_call (.hash _) rfl, by cases o]
    have := H G RG E (fun s => wit s.1) _ q d h n st (fun s => v s.1) pl'
    have a := meet_env (Core.read (Core.beside E E₀) (proving Γ fun s => wit s.1)) B (plays_iff.1 pk).2
    have b := meet_env ((Core.beside E E₀).served (T.host fun s => wit s.1) (T.start, [])) B (plays_iff.1 pk).2
    simp only [Env.Pr, ← Core.Proof.law_via, ← Env.law_serve] at a b
    have r : (B.via (proving (RG := RG) (unnumbered Γ) wit)).Same ((B.via numb).via (proving Γ fun s => wit s.1)) := by
      rw [via_via]
      refine .via_host _ fun c => ?_
      rcases c with x | c | s
      iterate 2 exact .refl _
      simp only [proving, numb, via_bind, via_sample, via_map, via_call]
      rcases wit s with _ | w
      · exact (Same.sample_const (unif N) _).symm
      · exact .of_eq (congrArg (Prog.draw _) (funext fun _ => own_map ..))
    have s : (Prod.fst <$> B.serve (T.unnumbered.host (RG := RG) wit) (T.unnumbered.start, [])).Same
        (Prod.fst <$> (B.via numb).serve (T.host fun s => wit s.1) (T.start, [])) := by
      rw [serve_via]
      have := Pads.serve_same_inv (fun u : T.unnumbered.σ × List S => u.1) (h := T.unnumbered.host (RG := RG) wit)
        (h' := fun c u => (numb c).serve (T.host fun s => wit s.1) u) (Inv := fun u => ∀ x ∈ u.1.2, x.1 ∈ u.2) (fun c u i => ?_) (fun c u i => ?_) B
        ((T.start, []), []) nofun
      · exact (Same.of_eq (by rw [Functor.map_map]; rfl)).trans (this.map Prod.fst)
      · rcases c with x | c | s
        · exact fun _ => i
        · exact leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ => i)
        · simp only [Tester.host]; split
          · refine leaves_map_iff.2 (leaves_own fun ν => leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ => ?_))
            exact List.forall_mem_cons.2 ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ (i x hx)⟩
          · exact i
      · rcases c with x | c | s
        · exact .refl _
        · refine .of_eq ?_
          have : ((T.unnumbered.guess u.1 c).any fun x => x.1 ∈ u.2 ∧ wit x.1 = some x.2) =
              (T.guess u.1.1 c).any fun x => x.1 ∈ u.1.2 ∧ wit x.1.1 = some x.2 := by
            simp only [Tester.unnumbered]
            rcases T.guess u.1.1 c with _ | x; rfl
            by_cases m : x.1 ∈ u.1.2 <;> simp [Option.filter, m, i]
          simp only [Tester.host, numb, Functor.map_map, this]; erw [serve_call]
          simp only [Tester.host, Tester.answer, Tester.unnumbered]; congr!
        · have e (v : T.σ × List (S × N)) : (numb (RG := RG) (.prove s ())).serve (T.host fun s => wit s.1) v = sample (unif N) >>= fun ν =>
              (fun r => (r.1.map (ν, ·), r.2)) <$> T.host (fun s => wit s.1) (.prove (s, ν) ()) v := by
            simp only [numb, serve_seq, serve_sample, bind_map_left, serve_map, serve_call]
          refine .trans ?_ (.of_eq (e u.1).symm)
          simp only [Tester.host]
          split
          · exact .of_eq (by simp only [Tester.unnumbered, own_bind, own_sample, own_map, _root_.map_bind, Functor.map_map])
          · exact (Same.sample_const (unif N) _).symm
    rw [gap, r.pr, s.pr]
    simp only [gap, Env.Pr] at this ⊢
    rw [abs_sub_comm] at b
    refine (abs_sub_le _ _ _).trans ((add_le_add a ((abs_sub_le _ _ _).trans (add_le_add this b))).trans_eq (by ring))
  · simp only [System.incomplete, LawfulMonad.bind_assoc, bind_map_left, unnumbered, bare, own_bind, own_sample]
    refine congrArg _ (bind_congr fun x => bind_congr fun ν => bind_congr fun π => ?_)
    cases π <;> rfl
theorem numberedTrees : NumberedTrees := fun F K Key Pub U Y S I _ C e rel J => by
  refine ⟨fun i a => ?_, fun a r b p hB hτ hc hb hJ => ?_⟩
  · let _ := a.fin; let _ := a.ne
    have : Finite (((Job.numbered (J i) (Bits (Fin 128))).live F).lists C).St :=
      .of_injective (β := (((J i).live F).lists C).St × Bits (Fin 128)) (fun t => (⟨t.1.1, t.2⟩, t.1.2)) fun x y e =>
        Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2) e))
    let _ := Fintype.ofFinite (((Job.numbered (J i) (Bits (Fin 128))).live F).lists C).St
    have : Nonempty (((Job.numbered (J i) (Bits (Fin 128))).live F).lists C).St := a.ne.elim fun t => ⟨⟨(t.1, 0), t.2⟩⟩
    exact ⟨{ counter := a.counter, Y := ⟨a.Y.b, a.Y.ctr, a.Y.cut, fun i => even_any (a.Y.even i), a.Y.com⟩ }, rfl⟩
  · obtain ⟨x, y, z⟩ := cipherTrees F K Key Pub U Y _ I C e _ (fun i => Job.numbered (J i) (Bits (Fin 128))) a r b p hB hτ hc hb hJ
    have : ∀ z, Nonempty (Part.Ans (fun i => (a i).part e) z) := fun
      | .inl _ => inferInstanceAs (Nonempty F.Seed) | .inr z => ⟨(((a z.1).part e).law z.2).support_nonempty.some⟩
    obtain ⟨u, v, w, -⟩ := numbers _ _ _ _ _ (Bits (Fin 128)) _ rel _ _ (Part.env (fun i => (a i).part e) (cipher F))
    refine ⟨u _ x, fun keep => ?_, w _ _ _ z⟩
    have := v _ y keep
    rwa [bits, Nat.cast_pow, Nat.cast_ofNat] at this
end Vrf.Transparency.Post
