import Vrf.Transparency.Cipher.Proof.Join
/-! Hiding, one shape after another. -/
noncomputable section
namespace Vrf.Transparency.Post.Part
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Core Vrf.Qrom Function Ctr
variable {S W C I G α : Type} {VC : C → Type} {RG : G → Type} {rel : S → W → Prop} (A : I → Part rel VC) (wit : S → Option W)

abbrev Req (G : Type) := Ask G (C ⊕ Σ i, (A i).Z) S Unit
abbrev Hold := (tester A).σ × List S
def note (s : S) (u : Hold A) : Hold A := (u.1, if (wit s).isSome then s :: u.2 else u.2)
/-- The part that a call concerns. -/
def zone : Req A G → Option I | .hash (.inr z) => some z.1 | .prove s _ => (spot A s).map (·.1) | _ => none
def after : Req A G → Hold A → Hold A | .prove s _, u => note A wit s u | _, u => u
/-- The parts in `J` are simulated. -/
def mixed (J : Finset I) (c : Req A G) (u : Hold A) : World RG (Ans A) (c.Reply RG (Ans A) (Σ i, (A i).P) × Hold A) :=
  if ∃ j ∈ zone A c, j ∈ J then (tester A).host wit c u else (·, after A wit c u) <$> proving (system A) wit c
theorem mixed_empty (B : Asker RG (Ans A) S Unit _ α) (u) : Prod.fst <$> B.serve (mixed A wit ∅) u = B.via (proving (system A) wit) :=
  serve_fst (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _) (fun c u _ => by simp [mixed]) B trivial
theorem mixed_univ [Fintype I] : mixed (RG := RG) A wit Finset.univ = (tester A).host wit := by
  funext c u
  unfold mixed; split; rfl
  next h =>
  rcases c with g | (c | z) | s
  · rfl
  · rfl
  · simp [zone] at h
  · have : spot A s = none := by cases e : spot A s; rfl; simp [zone, e] at h
    rcases e : wit s with _ | w <;> simp [Tester.host, proving, after, note, e, system, bare, tester, this] <;> rfl
def partWit (i : I) (t : (A i).St) : Option W :=
  if spot A ((A i).claim t) = some ⟨i, t⟩ then (wit ((A i).claim t)).map ((A i).turn t) else none
def ask {Z S P : Type} {V : Z → Type} : (c : G ⊕ Z) → Asker RG V S Unit P (Two RG V c)
  | .inl g => call (R := Ask.Reply RG V P) (.other g) | .inr z => call (R := Ask.Reply RG V P) (.hash z)
variable (J : Finset I) (i : I) (g : Tb A)
def rest (c : Req A G) (u : Hold A) : Asker RG (Two VC (A i).V) (A i).St Unit (A i).P (c.Reply RG (Ans A) (Σ i, (A i).P) × Hold A) :=
  ((mixed A wit J c u).via (onRight (dn A i g))).via ask
/-- The player against the part `i` runs the other parts. -/
def side : (c : Req A G) → Hold A → Asker RG (Two VC (A i).V) (A i).St Unit (A i).P (c.Reply RG (Ans A) (Σ i, (A i).P) × Hold A)
  | .hash (.inr ⟨j, z⟩), u => if h : j = i then by subst h; exact (·, u) <$> call (R := Ask.Reply RG (Two VC _) _) (.hash (Sum.inr z))
      else rest A wit J i g (.hash (.inr ⟨j, z⟩)) u
  | .prove s v, u => ((spot A s).bind (pick i)).elim (rest A wit J i g (.prove s v) u) fun t =>
      (fun π => (π.map (Sigma.mk i), note A wit s u)) <$> call (R := Ask.Reply RG _ _) (.prove t ())
  | c, u => rest A wit J i g c u
variable {A i}
theorem cases_spot (s : S) : (∃ t, spot A s = some ⟨i, t⟩) ∨ ((spot A s).bind (pick i) = none ∧ zone (G := G) A (.prove s ()) ≠ some i) := by
  rcases e : spot A s with _ | ⟨j, t⟩
  · exact .inr ⟨rfl, by simp [zone, e]⟩
  · by_cases h : j = i
    · subst h; exact .inl ⟨t, rfl⟩
    · exact .inr ⟨by simp [pick, h], by simp [zone, e, h]⟩
theorem side_cases (c : Req A G) : (∃ z, c = .hash (.inr ⟨i, z⟩)) ∨ (∃ s t, c = .prove s () ∧ spot A s = some ⟨i, t⟩) ∨
    (zone A c ≠ some i ∧ ∀ u, side (RG := RG) A wit J i g c u = rest A wit J i g c u) := by
  rcases c with x | (x | ⟨j, z⟩) | s
  · exact .inr (.inr ⟨nofun, fun _ => rfl⟩)
  · exact .inr (.inr ⟨nofun, fun _ => rfl⟩)
  · by_cases h : j = i
    · subst h; exact .inl ⟨z, rfl⟩
    · exact .inr (.inr ⟨by simpa [zone] using h, fun _ => dif_neg h⟩)
  · rcases cases_spot (G := G) (i := i) s with ⟨t, e⟩ | ⟨e, n⟩
    · exact .inr (.inl ⟨s, t, rfl, e⟩)
    · exact .inr (.inr ⟨n, fun _ => by simp only [side, e, Option.elim_none]⟩)
theorem side_hash (z u) : side (RG := RG) A wit J i g (.hash (.inr ⟨i, z⟩)) u = (·, u) <$> call (R := Ask.Reply RG (Two VC _) _) (.hash (Sum.inr z)) := dif_pos rfl
theorem side_prove {s t} (e : spot A s = some ⟨i, t⟩) (u) : side (RG := RG) A wit J i g (.prove s ()) u =
    (fun π => (Option.map (Sigma.mk (β := fun i => (A i).P) i) π, note A wit s u)) <$> call (R := Ask.Reply RG (Two VC (A i).V) (A i).P) (.prove t ()) := by simp [side, e, pick]
theorem partWit_eq {s t} (e : spot A s = some ⟨i, t⟩) : partWit A wit i t = (wit s).map ((A i).turn t) := by
  have : (A i).claim t = s := claim_spot A e
  rw [partWit, this, if_pos e]
theorem side_real (hi : i ∉ J) (c u) : (side (RG := RG) A wit J i g c u).via (proving (A i).Γ (partWit A wit i)) =
    (mixed A wit J c u).via (onRight (dn A i g)) := by
  rcases side_cases (i := i) wit J g c with ⟨z, rfl⟩ | ⟨s, t, rfl, e⟩ | ⟨-, e⟩
  · simp [side_hash, mixed, zone, hi, proving, after, onRight, down_self]
  · simp only [side_prove wit J g e, mixed, zone, e, via_map, via_call, proving, partWit_eq wit e, after]
    rcases wit s with _ | w <;> simp [hi, own_onRight, system, bare, e, up_self]
    rfl
  · rw [e, rest, via_via]
    exact (congrArg (Prog.via · _) (funext fun | .inl _ | .inr _ => rfl)).trans (via_self _)
/-- What the other parts do. -/
theorem rest_shape {c : Req A G} (n : zone A c ≠ some i) (u : Hold A) : (∃ x, c = .other x) ∨ (∃ x, c = .hash (.inl x)) ∨
    (∃ z v, c = .hash (.inr z) ∧ HEq ((mixed (RG := RG) A wit J c u).via (onRight (dn A i g))) (pure (v, u) : World RG (Two VC (A i).V) (Ans A (.inr z) × Hold A))) ∨
    ∃ s, c = .prove s () := by
  rcases c with x | (x | ⟨j, z⟩) | s
  · exact .inl ⟨x, rfl⟩
  · exact .inr (.inl ⟨x, rfl⟩)
  · have h : j ≠ i := by simpa [zone] using n
    refine .inr (.inr (.inl ?_))
    unfold mixed; split
    · simp only [Tester.host, Tester.answer]
      generalize (tester A).set _ _ _ = o
      rcases o with _ | v
      · exact ⟨_, g ⟨j, z⟩, rfl, heq_of_eq (by simp [onRight, down_other A h]; rfl)⟩
      · exact ⟨_, v, rfl, .rfl⟩
    · exact ⟨_, g ⟨j, z⟩, rfl, heq_of_eq (by simp [proving, after, onRight, down_other A h]; rfl)⟩
  · exact .inr (.inr (.inr ⟨s, rfl⟩))
theorem rest_prove {k} (sh : ∀ j, (A j).Shares k) {s} (n : zone (G := G) A (.prove s ()) ≠ some i) (u : Hold A) :
    ∃ (β : Type) (p : Prog C VC β) (f : β → _), Law.Calls Qrom.all p k ∧
      (mixed (RG := RG) A wit J (.prove s ()) u).via (onRight (dn A i g)) = f <$> own (left p) := by
  rcases e : spot A s with _ | ⟨j, t⟩
  · refine ⟨Unit, pure (), fun _ => (none, note A wit s u), trivial, ?_⟩
    rcases e' : wit s with _ | w <;> simp [mixed, zone, e, e', proving, after, system, bare] <;> rfl
  have h : j ≠ i := by simpa [zone, e] using n
  rcases e' : wit s with _ | w
  · exact ⟨Unit, pure (), fun _ => (none, u), trivial, by simp [mixed, e', proving, after, note, Tester.host]; split <;> rfl⟩
  unfold mixed; split
  · exact ⟨_, _, _, calls_off A j g ((sh j).simulate t (u.1 j)), by
      simp only [Tester.host, e', tester, e, Option.isSome_some, if_true, Option.elim_some, own_map, Functor.map_map]
      erw [via_map, own_onRight, up_other A h]; rfl⟩
  · exact ⟨_, _, _, calls_off A j g ((sh j).prove t ((A j).turn t w)), by
      simp only [proving, e', system, bare, e, Option.elim_some, own_map, Functor.map_map]
      erw [via_map, own_onRight, up_other A h]⟩
theorem plays_side [∀ x, Nonempty (RG x)] [∀ c, Nonempty (VC c)] {k} (sh : ∀ j, (A j).Shares k) {B : Asker RG (Ans A) S Unit _ α} {q d h n}
    (hB : Vole.Plays 1 q d h n B) (u) : Vole.Plays 1 q d (h + n * k) n (Prod.fst <$> B.serve (side A wit J i g) u) := by
  have : ∀ z, Nonempty (Ans A z) := fun | .inl _ => inferInstanceAs (Nonempty (VC _)) | .inr z => ⟨g z⟩
  refine plays_serve hB (fun c u o => ?_) (fun s u => ?_) u
  · rcases side_cases (i := i) wit J g c with ⟨z, rfl⟩ | ⟨s, t, rfl, e⟩ | ⟨n, e⟩
    · exact ⟨_, reads_call (.hash (Sum.inr z)) rfl, side_hash ..⟩
    · cases o
    rw [e, rest]
    rcases rest_shape wit J g n u with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨z, v, rfl, e⟩ | ⟨s, rfl⟩
    · exact ⟨_, reads_call (.other x) rfl, by simp [mixed, zone, proving, after, onRight, ask]⟩
    · exact ⟨_, reads_call (.hash (Sum.inl x)) rfl, by simp [mixed, zone, proving, after, onRight, ask]⟩
    · exact ⟨pure v, trivial, by rw [eq_of_heq e]; rfl⟩
    · cases o
  · rcases side_cases (i := i) wit J g (.prove s ()) with ⟨z, ⟨⟩⟩ | ⟨s, t, ⟨⟩, e⟩ | ⟨n, e⟩
    · rw [side_prove wit J g e]; exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
    obtain ⟨β, p, f, a, e'⟩ := rest_prove wit J g sh n u
    rw [e, rest, e', via_map, own, left, via_via, via_via]
    simp only [via_call, ask]
    exact ⟨Vole.lawCalls_map _ (calls_via_one (o := Qrom.all) (o' := hsh) (fun _ => Hop.calls_call _ le_rfl) a),
      Vole.lawCalls_map _ (Vole.lawCalls_mono (calls_via_zero (o' := prv) (fun _ => Hop.calls_call _ le_rfl) _) zero_le_one)⟩
theorem once_side {B : Asker RG (Ans A) S Unit _ α} (hB : Once (fun _ _ => True) B []) (u) :
    Once (fun _ _ => True) (Prod.fst <$> B.serve (side A wit J i g) u) [] := by
  refine (hB.serve (A i).claim (fun c u l => ?_) (l' := []) (fun _ => id) u).map fun _ _ _ => trivial
  rcases side_cases (i := i) wit J g c with ⟨z, rfl⟩ | ⟨s, t, rfl, e⟩ | ⟨-, e⟩
  · rw [side_hash]; exact .inl fun _ => rfl
  · exact .inr ⟨t, by rw [claim_spot A e], fun n => by rw [side_prove wit J g e]; exact ⟨n, fun _ => rfl⟩⟩
  · rw [e]; exact .inl (once_via _ fun | .inl _ | .inr _ => fun _ => rfl)
theorem quiet_serve {a : Part rel VC} {k} (sh : a.Shares k) (w) (p : Prog C VC α) (τ) :
    ((own (left p) : World RG _ α).via ask).serve (a.T.host w) τ = (·, τ) <$> own (left p) := by
  simp only [own, left, via_via, serve_via, via_call, ask, serve_call, Tester.host, Tester.answer, sh.set, Option.elim_none, serve_still]
/-- The state of the whole simulator, from that of the player and that of the part. -/
def join (x : Hold A × (A i).T.σ × List (A i).St) : Hold A := (update x.1.1 i x.2.1, x.1.2)
def Inv (x : Hold A × (A i).T.σ × List (A i).St) : Prop := ∀ t, spot A ((A i).claim t) = some ⟨i, t⟩ → (t ∈ x.2.2 ↔ (A i).claim t ∈ x.1.2)
theorem mixed_other {c : Req A G} (n : zone A c ≠ some i) (u : Hold A) (v) : mixed (RG := RG) A wit (insert i J) c (update u.1 i v, u.2) =
    (fun r => (r.1, update r.2.1 i v, r.2.2)) <$> mixed A wit J c u := by
  have e : (∃ j ∈ zone A c, j ∈ insert i J) ↔ ∃ j ∈ zone A c, j ∈ J :=
    exists_congr fun j => and_congr_right fun h => by rw [Finset.mem_insert, or_iff_right fun e : j = i => n (e ▸ h)]
  simp only [mixed, e]
  split
  · rcases c with x | (x | ⟨j, z⟩) | s
    · rfl
    · rfl
    · have h : j ≠ i := by simpa [zone] using n
      simp only [Tester.host, Tester.answer, tester, update_of_ne h]
      erw [Functor.map_map]
    · rcases e : spot A s with _ | ⟨j, t⟩
      · simp only [Tester.host, tester, e]; split <;> rfl
      have h : j ≠ i := by simpa [zone, e] using n
      simp only [Tester.host, tester, e, Option.elim_some, update_of_ne h, update_comm h.symm]
      split
      · simp only [own_map, Functor.map_map]; erw [Functor.map_map]
      · rfl
  · rw [Functor.map_map]; cases c <;> rfl
theorem step_sim {k} (sh : ∀ j, (A j).Shares k) (c) (u : Hold A) (v : (A i).T.σ) (l : List (A i).St) (I₀ : Inv (u, v, l)) :
    let p := (fun r => (r.1.1, r.1.2, r.2)) <$> (side (RG := RG) A wit J i g c u).serve ((A i).T.host (partWit A wit i)) (v, l)
    Leaves (fun r => Inv r.2) p ∧ (fun r => (r.1, join r.2)) <$> p = (mixed A wit (insert i J) c (join (u, v, l))).via (onRight (dn A i g)) := by
  dsimp only
  rcases side_cases (i := i) wit J g c with ⟨z, rfl⟩ | ⟨s, t, rfl, e⟩ | ⟨n, e⟩
  · simp only [side_hash, serve_map, serve_call, Tester.host, Functor.map_map]
    refine ⟨leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ => I₀), ?_⟩
    rw [mixed, if_pos ⟨i, rfl, Finset.mem_insert_self ..⟩]
    simp only [Tester.host, Tester.answer, tester, join, update_self]
    have : (((A i).T.guess v (.inr z)).any fun y => y.1 ∈ l ∧ partWit A wit i y.1 = some y.2) =
        (((A i).T.guess v (.inr z)).bind fun y => if spot A ((A i).claim y.1) = some ⟨i, y.1⟩ then
          some ((A i).claim y.1, ((A i).turn y.1).symm y.2) else none).any fun y => y.1 ∈ u.2 ∧ wit y.1 = some y.2 := by
      rcases (A i).T.guess v (.inr z) with _ | ⟨t, w⟩; rfl
      by_cases h : spot A ((A i).claim t) = some ⟨i, t⟩
      · have := I₀ t h
        rcases e : wit ((A i).claim t) with _ | w' <;> simp_all [partWit, Equiv.eq_symm_apply]
      · simp [partWit, h]
    erw [← this]
    generalize (Option.any _ _) = b
    erw [via_map, own_onRight]
    refine congrArg _ (congrArg _ ?_)
    rcases (A i).T.set v b (.inr z) with _ | y
    · exact ((via_call (dn A i g) (.inr ⟨i, z⟩)).trans (by rw [dn, onRight, down_self]; rfl)).symm
    · rfl
  · have c : (A i).claim t = s := claim_spot A e
    rw [side_prove wit J g e, mixed, if_pos ⟨i, by simp [zone, e], Finset.mem_insert_self ..⟩]
    simp only [serve_map, serve_call, Tester.host, partWit_eq wit e, note]
    rcases wit s with _ | w
    · exact ⟨I₀, rfl⟩
    simp only [Option.map_some, Option.isSome_some, if_true, tester, e, Option.elim_some, join, update_self, own_map, update_idem]
    refine ⟨?_, by erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, via_map, own_onRight, up_self]; rfl⟩
    refine leaves_map_iff.2 (leaves_map_iff.2 (leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ t' h' => ?_)))
    simp only [List.mem_cons, I₀ t' h']
    refine or_congr_left ⟨fun e' => e' ▸ c, fun e' => ?_⟩
    rw [e', e] at h'
    exact (eq_of_heq (Sigma.mk.inj (Option.some.inj h')).2).symm
  rw [e, rest, join, mixed_other wit J n]
  erw [via_map (onRight _)]
  rcases rest_shape (RG := RG) wit J g n u with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨z, y, rfl, e⟩ | ⟨s, rfl⟩
  · exact ⟨by simp only [mixed]; split <;> exact fun _ => I₀, by simp [mixed, zone, proving, after, onRight, ask, Tester.host, join]; rfl⟩
  · have := (sh i).set
    simp only [mixed, zone, proving, after, onRight, ask, Tester.host, join, Option.mem_def, reduceCtorEq, false_and, exists_false, if_false,
      via_map, via_call, own_call, serve_map, serve_call, Tester.answer, this, Option.elim_none, Functor.map_map]
    exact ⟨fun _ => I₀, rfl⟩
  · rw [eq_of_heq e]; exact ⟨I₀, rfl⟩
  · obtain ⟨β, p, f, -, e'⟩ := rest_prove (RG := RG) wit J g sh n u
    have keep : Leaves (fun r => r.2.2 = u.2 ∨ r.2.2 = s :: u.2) (mixed (RG := RG) A wit J (.prove s ()) u) := by
      simp only [mixed, Tester.host, after, note]
      split <;> split <;> first | exact .inl rfl | exact leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ => by simp)
    have := leaves_via keep (onRight (dn A i g))
    rw [e'] at this ⊢
    simp only [via_map, serve_map, quiet_serve (sh i), Functor.map_map, join]
    refine ⟨leaves_map_iff.2 (leaves_mono (leaves_map_iff.1 this) fun b hb t h => ?_), by erw [Functor.map_map]; rfl⟩
    have ne : (A i).claim t ≠ s := fun e => n (by simp [zone, ← e, h])
    rcases hb with hb | hb <;> simp only [hb, List.mem_cons, ne, false_or] <;> exact I₀ t h
theorem side_sim {k} (sh : ∀ j, (A j).Shares k) (B : Asker RG (Ans A) S Unit _ α) :
    Prod.fst <$> (Prod.fst <$> B.serve (side A wit J i g) ((tester A).start, [])).serve ((A i).T.host (partWit A wit i)) ((A i).T.start, []) =
      (Prod.fst <$> B.serve (mixed A wit (insert i J)) ((tester A).start, [])).via (onRight (dn A i g)) := by
  have := serve_abs_inv join (h' := fun c u => (mixed A wit (insert i J) c u).via (onRight (dn A i g))) (fun c x h => (step_sim wit J g sh c x.1 x.2.1 x.2.2 h).1) (fun c x h => (step_sim wit J g sh c x.1 x.2.1 x.2.2 h).2) B
    (s := (((tester A).start, []), (A i).T.start, [])) fun _ _ => by simp
  rw [show join (i := i) (((tester A).start, []), (A i).T.start, []) = ((tester A).start, []) from Prod.ext (update_eq_self ..) rfl] at this
  rw [via_map, via_serve, serve_map, serve_serve_pair, ← this]
  simp only [Functor.map_map]
theorem hides [Fintype I] [∀ c, Nonempty (VC c)] (X : Env C VC) (keep k) (ε : I → _)
    (H : ∀ i, (A i).Shares k ∧ Hides (A i).Γ (A i).T ((A i).alone X) keep (ε i)) :
    Hides (system A) (tester A) (env A X) keep fun q d h n => ∑ i, ε i q d (h + n * k) n := fun G RG E wit B q d h n st hw pl => by
  have : ∀ x, Nonempty (RG x) := fun x => ⟨(E.answer x E.start.support_nonempty.some).support_nonempty.some.1⟩
  have : ∀ z, Nonempty (Ans A z) := fun
    | .inl _ => inferInstanceAs (Nonempty (VC _)) | .inr z => ⟨((A z.1).law z.2).support_nonempty.some⟩
  let P (J) := (beside E (env A X)).Pr (Prod.fst <$> (kept keep B).serve (mixed A wit J) ((tester A).start, []))
  have step (J i) (hi : i ∉ J) : |P J - P (insert i J)| ≤ ε i q d (h + n * k) n := (mix A i X E).gap fun g => by
    have := (H i).2 G RG E (partWit A wit i) _ q d _ n st (fun t w m => by
      unfold partWit at m; split at m
      · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 m; exact ((A i).iff ..).2 (hw _ _ hv)
      · cases m) (plays_side wit J g (fun j => (H j).1) (plays_kept pl keep) ((tester A).start, []))
    rw [kept_once fun e => once_side wit J g (by subst e; exact once_kept B) _, gap, side_sim wit J g fun j => (H j).1, via_map, via_serve] at this
    rw [via_map, via_serve, ← funext₂ (side_real wit J g hi)]; exact this
  have all (J) : |P ∅ - P J| ≤ ∑ i ∈ J, ε i q d (h + n * k) n := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih => rw [Finset.sum_insert hi]; linarith [abs_sub_le (P ∅) (P J) (P (insert i J)), step J i hi]
  simpa only [gap, P, mixed_empty, mixed_univ] using all Finset.univ
end Vrf.Transparency.Post.Part
namespace Vrf.Transparency.Post
theorem sharedJoins : SharedJoins := fun _ _ _ _ _ _ _ _ A X => ⟨Part.sound A X, Part.hides X, fun _ _ _ => Part.lawful A⟩
end Vrf.Transparency.Post
