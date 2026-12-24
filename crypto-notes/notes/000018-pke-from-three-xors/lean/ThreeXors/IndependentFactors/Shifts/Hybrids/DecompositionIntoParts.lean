import ThreeXors.IndependentFactors.Shifts.Hybrids.EntriesAndParts
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.WeightedIdentity

/-! # The revealed tables are sums of outputs of bundles

This is Lemma 27.10. Each revealed table is the sum of its parts (`Keys.shown_eq`), and its space is the sum of their
spaces (`Whole.space_eq`). Both proofs go through the kinds of revealed tables one by one. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial Whole

variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε}

/-- The parts of each revealed table, listed by its kind. This is `partTarget` read backward (`partTarget_eq_iff`). -/
private def Whole.HasPart : S.Shown → S.Part → Prop
  | .inl (.inl (.ren u j l)), a => ∃ o, (S.ren u j).group o = l ∧ .inl (.ren u j o) = a
  | .inl (.inl (.nrm u τ)), a => ∃ o, o.2 = τ ∧ .inl (.nrm u o) = a
  | .inl (.inl (.shr u ty l)), a => .inr (.inl ((u, ty), l)) = a
  | .inl (.inl (.cp u ty l)), a => ∃ o, S.cpGroup u o = l ∧ .inl (.cp u ty o) = a
  | .inl (.inl (.key u ty e b)), a => ∃ h y, .inl (.key u ty e b y h) = a
  | .inl (.inl (.copy h g)), a => .inl (.copy h g) = a
  | .inl (.inr l), a => .inr (.inr (.inl l)) = a
  | .inr (.inl (.inl g)), a => ∃ h, .inl (.real ⟨g, h⟩) = a
  | .inr (.inl (.inr (.inl l))), a => .inl (.cell l .B) = a
  | .inr (.inl (.inr (.inr (.inl x)))), a => .inl (.cell x.1 (.Q x.2)) = a
  | .inr (.inl (.inr (.inr (.inr l)))), a => .inr (.inr (.inr (.inl l))) = a
  | .inr (.inr (.inl none)), a => .inl .shift = a
  | .inr (.inr (.inl (some l))), a => .inr (.inr (.inr (.inr (.inl l)))) = a
  | .inr (.inr (.inr (.inl g))), a => .inr (.inr (.inr (.inr (.inr (.inl g))))) = a
  | .inr (.inr (.inr (.inr (.inl x)))), a => .inr (.inr (.inr (.inr (.inr (.inr x))))) = a
  | .inr (.inr (.inr (.inr (.inr l)))), a => .inl (.cell l .L) = a

private theorem Whole.partTarget_eq_iff {t : S.Shown} {a : S.Part} : S.partTarget a = t ↔ HasPart t a := by
  constructor
  · rintro rfl
    rcases a with (_ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _⟩ | _) | _ | _ | _ | _ | _ | _
    all_goals first | rfl | exact ⟨_, rfl, rfl⟩ | exact ⟨_, _, rfl⟩ | exact ⟨Subtype.property (p := (· ≠ none)) _, rfl⟩
  · rcases t with ((_ | _ | _ | _ | _ | _) | _) | (_ | _ | _ | _) | (_ | _) | _ | _ | _
    all_goals first | (rintro rfl; rfl) | (rintro ⟨_, rfl, rfl⟩; rfl) | (rintro ⟨_, _, rfl⟩; rfl)

section Values
variable (k : μ.Keys) (f : S.Fixed)

/-- A sum over the parts of a revealed table can be taken along any enumeration `e` of them. -/
private theorem sum_parts_eq_sum {I : Type} {t : S.Shown} {T : Finset I} (e : I → S.Part) (inj : e.Injective)
    (h : ∀ a, HasPart t a ↔ ∃ i ∈ T, e i = a) (g : S.Part → S.Tb) :
    ∑ a with S.partTarget a = t, g a = ∑ i ∈ T, g (e i) := by
  rw [← sum_image inj.injOn]
  exact sum_congr (Finset.ext fun a => by simp only [mem_filter_univ, partTarget_eq_iff, h, mem_image]) fun _ _ => rfl

/-- The sum over the parts of a revealed table that has only one. -/
private theorem sum_parts_of_single {t : S.Shown} {a₀ : S.Part} (h : ∀ a, HasPart t a ↔ a₀ = a) (g : S.Part → S.Tb) :
    ∑ a with S.partTarget a = t, g a = g a₀ :=
  (sum_parts_eq_sum (T := {()}) (fun _ => a₀) (fun _ _ _ => rfl) (by simpa using h) g).trans (sum_singleton ..)

/-- The sum over the parts of a revealed table that has none. -/
private theorem sum_parts_of_empty {t : S.Shown} (h : ∀ a, ¬HasPart t a) (g : S.Part → S.Tb) :
    ∑ a with S.partTarget a = t, g a = 0 :=
  sum_eq_zero fun a ha => (h a (partTarget_eq_iff.1 (mem_filter.1 ha).2)).elim

/-- The output of a root bundle, with the sum of its roots written as a polynomial. -/
private theorem part_entry (e : S.Entry) (I : Fintype e.Comp) :
    k.part f (.inl e) = S.ev k.roots (∑ h ∈ @univ _ I, S.sym (e.raw h, [])) + k.msg f (k.products f) e := by
  rw [map_sum]
  refine congrArg (· + _) (sum_congr (by congr!) fun h _ => ?_)
  rw [Ledger.sym, dite_eq_left (e.isRoot h)]
  exact (eval_X _).symm

/-- If the message of a root bundle is the value of a polynomial `m`, then its output is the value of the post, which is
`m` plus the roots. -/
private theorem part_eq_post_sym (e : S.Entry) (I : Fintype e.Comp) {m : S.P}
    (hm : k.msg f (k.products f) e = S.ev k.roots m) :
    k.part f (.inl e) = S.ev k.roots (m + ∑ h ∈ @univ _ I, S.sym (e.raw h, [])) := by
  rw [part_entry k f e I, hm, map_add, add_comm]

/-- The same, with the roots written as variables. -/
private theorem part_eq_post_X (e : S.Entry) (I : Fintype e.Comp) {m : S.P}
    (hm : k.msg f (k.products f) e = S.ev k.roots m) :
    k.part f (.inl e) = S.ev k.roots (m + ∑ h ∈ @univ _ I, X (e.root h, [])) :=
  (part_eq_post_sym k f e I hm).trans (congrArg (S.ev k.roots <| m + ·) (sum_congr rfl fun h _ => dite_eq_left (e.isRoot h)))

/-- At the true selected shares, the message for the first factor of a share is that factor, whether the share is
selected or not. -/
private theorem msg_cp (u ty o) : k.msg f (k.products f) (.cp u ty o) = S.ev k.roots (μ.fst k.shares u ty o) :=
  ite_eq_right_iff.2 fun h => congrFun (ite_eq_left h) 0

/-- What is posted under the planted roots of side `e` reads only the shares of that bin and side. -/
private theorem inOut_congr {b b' : S.Snd} {u ty e a y}
    (h : ∀ ty j, S.toEngine.side u j = e → b u ty (y, j) = b' u ty (y, j)) :
    Engine.inOut b u ty e a y = Engine.inOut b' u ty e a y := by
  cases a <;> simp only [Engine.inOut, Bool.cond_true, Bool.cond_false]
  exact sum_congr rfl fun x hx => congrArg (C · * _) (h _ _ (mem_filter.1 hx).2)

/-- At the true selected shares, the message under planted roots is the factor that the batch posts there. -/
private theorem msg_key (u ty e a y h) :
    k.msg f (k.products f) (.key u ty e a y h) = S.ev k.roots (μ.out k.shares u ty e a y) := by
  rw [Maps.Keys.msg]
  split_ifs with live
  · rw [Print.out, dite_eq_left live.1]
    exact congrArg _ (inOut_congr fun _ _ side => congrFun (ite_eq_left (side.trans live.2)) 1)
  · rfl

/-- A vertex whose root is not valid counts as 0. -/
private theorem sym_eq_zero {r : Root S.toSetting} (base : ¬S.IsBase r) (new : ∀ G n, ¬S.IsNew G n r) (β) :
    S.sym (r, β) = 0 :=
  dite_eq_right fun h => (Ledger.before_iff.1 h).elim base fun ⟨_, _, h⟩ => new _ _ h

/-- An aggregate that is a sum of posts is the sum of the outputs of the root bundles `e o` of these posts. -/
private theorem ev_aggregate_eq_sum_parts {O L : Type} {_ : Fintype O} {cls : O → L} {p : O → S.P} {l : L} {t : S.Shown}
    (e : O → S.Entry) (inj : e.Injective) (h : ∀ a, HasPart t a ↔ ∃ o, cls o = l ∧ .inl (e o) = a)
    (val : ∀ o, k.part f (.inl (e o)) = S.ev k.roots (p o)) :
    S.ev k.roots (Post.letter cls p l) = ∑ a with S.partTarget a = t, k.part f a := by
  rw [Post.letter, map_sum, sum_parts_eq_sum (T := {o | cls o = l}) _ (Sum.inl_injective.comp inj)
    (fun a => by simpa only [mem_filter_univ, Function.comp] using h a)]
  exact sum_congr rfl fun o _ => (val o).symm

end Values

/-- Lemma 27.10: each revealed table is the sum of its parts. -/
theorem Maps.Keys.shown_eq (k : μ.Keys) (f : S.Fixed) (t : S.Shown) :
    k.shown f t = ∑ a with S.partTarget a = t, k.part f a := by
  -- Most revealed tables have a single part, which for `one` is a root bundle.
  have single (a) (h : ∀ a', HasPart (S.partTarget a) a' ↔ a = a') := (sum_parts_of_single h (k.part f)).symm
  have one (e : S.Entry) (I : Fintype e.Comp) (h : ∀ a, HasPart e.target a ↔ .inl e = a) :=
    ((sum_parts_of_single h _).trans (part_entry k f e I)).symm
  rcases t with ((⟨u, j, l⟩ | ⟨u, τ⟩ | _ | ⟨u, ty, l⟩ | ⟨u, ty, e, b⟩ | ⟨h, g⟩) | _) | (g | l | x | _) |
    (_ | _) | _ | _ | l
  -- The aggregates of the renamings, the normal forms, the sharings and the first factors of the shares.
  · exact ev_aggregate_eq_sum_parts k f (.ren u j) (by rintro _ _ ⟨⟩; rfl)
      (fun _ => .rfl) fun o => part_eq_post_X k f _ _ rfl
  · exact ev_aggregate_eq_sum_parts k f (.nrm u) (by rintro _ _ ⟨⟩; rfl)
      (fun _ => .rfl) fun o => part_eq_post_X k f _ _ rfl
  · exact single (.inr (.inl ((_, _), _))) fun _ => .rfl
  · exact ev_aggregate_eq_sum_parts k f (.cp u ty) (by rintro _ _ ⟨⟩; rfl)
      (fun _ => .rfl) fun o => part_eq_post_X k f _ _ (msg_cp ..)
  -- The aggregates under the planted roots. Away from the inputs, those with the bit 1 are empty sums.
  · refine (map_sum ..).trans ?_
    by_cases h : e = 0 ∨ u.1.chain = .inp
    · exact .symm ((sum_parts_eq_sum (fun y => .inl (.key u ty e b y h)) (by rintro _ _ ⟨⟩; rfl)
        (fun _ => by simp only [HasPart, exists_prop_of_true h, mem_univ, true_and]) _).trans
        (sum_congr rfl fun y _ => part_eq_post_sym k f _ _ (msg_key ..)))
    · rw [sum_parts_of_empty (by exact fun _ o => h o.1)]
      refine sum_eq_zero fun y _ => ?_
      rw [Print.out, dite_eq_right (not_or.1 h).2, ite_eq_right (not_or.1 h).1, zero_add]
      exact (congrArg _ (sum_eq_zero fun K _ => sym_eq_zero (S := S) (r := .rek ..) (h ·.2.2.2) (fun _ _ => id) _))
        |>.trans (map_zero _)
  -- The aggregates of the copies of the frames, and those of the noise factors.
  · exact (map_add ..).trans (one (.copy h g) _ fun _ => .rfl)
  · exact single (.inr (.inr (.inl _))) fun _ => .rfl
  -- The given tables m, t, q and p'. The frame `none` is not drawn.
  · by_cases h : g = none
    · rw [sum_parts_of_empty (by exact fun _ o => o.1 h)]
      exact (congrArg _ (sum_eq_zero fun o _ => sym_eq_zero (r := .real ..) (·.1 h) (fun _ _ => id) _)).trans
        (map_zero _)
    · exact (add_zero _).symm.trans (one (.real ⟨g, h⟩) _ fun _ => exists_prop_of_true h)
  · exact (add_zero _).symm.trans (one (.cell l .B) _ fun _ => .rfl)
  · exact (add_zero _).symm.trans (one (.cell x.1 (.Q x.2)) _ fun _ => .rfl)
  · exact single (.inr (.inr (.inr (.inl _)))) fun _ => .rfl
  -- The shifts, the tables H' and q', and the main cofactors.
  · exact (add_zero _).symm.trans (one .shift _ fun _ => .rfl)
  · exact single (.inr (.inr (.inr (.inr (.inl _))))) fun _ => .rfl
  · exact single (.inr (.inr (.inr (.inr (.inr (.inl _)))))) fun _ => .rfl
  · exact single (.inr (.inr (.inr (.inr (.inr (.inr _)))))) fun _ => .rfl
  · exact one (.cell l .L) _ fun _ => .rfl

/-- Lemma 27.10: the space of a revealed table is the sum of the spaces of its parts. -/
theorem Whole.space_eq (t : S.Shown) : S.space t = ⨆ (a) (_ : S.partTarget a = t), S.partSpace a := by
  have idx (V) : S.A.space V = ⨆ o : {o // S.A.IsIdx V o}, Bl (S.A.indexWindow o.1) := iSup_subtype'
  simp only [partTarget_eq_iff]
  rcases t with ((_ | ⟨u, τ⟩ | _ | _ | _ | _) | _) | (g | l | x | l) | (_ | l) | g | x | l
  all_goals simp only [HasPart, iSup_exists, iSup_and, iSup_comm (ι := S.Part), iSup_iSup_eq_right]
  -- The aggregates, whose spaces are defined as these sums.
  · rfl
  · simp only [iSup_prod, iSup_iSup_eq_left]
    rfl
  iterate 3 rfl
  · exact idx _
  · rfl
  -- The given tables. A space of the first design has one root for each of its windows.
  · by_cases h : g = none
    · simp [Whole.space, h]
    · rw [iSup_pos h, Whole.space, ite_eq_right (by simpa using h)]
      exact (Sys.chart_M S.good.graded.other g).trans (idx _)
  · exact (ite_eq_right nofun).trans (idx _)
  · exact (ite_eq_right nofun).trans (idx _)
  · exact (ite_eq_right nofun).trans (Lane.Data.space_L _ _ l).symm
  -- The shifts, the tables H' and q', and the main cofactors.
  · exact idx _
  · exact (Lane.Data.space_C _ _ l).symm
  · exact (Lane.Data.space_H _ _ S.numbered g).symm
  · exact (Lane.Data.space_Q _ _ S.numbered x.1 x.2).symm
  · exact idx _

end Pke.IndependentFactors.Shift
