import StatelessSigner.QuantumOracleShape
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
variable {t : Ty} {Q : ℕ} [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)

theorem gen_rel (ω : Om t Q) {rB rB' rH rH' r8 r8' bH bH' b8 b8' hp hp'} (q : Qry t)
    (hB : ∀ u, q = .b11 (ω.seed u) ∨ q = .b9 (ω.k1 u) ∨ q = .b12 (ω.k2 u) → (rB' u ↔ rB u))
    (hH : ∀ i, q = .evH (ptH A mk ω i) → (rH' i ↔ rH i))
    (h8 : ∀ u o m, q = .ev8 (pt8 A ω (u, ω.R u (o, m), m)) → (r8' u o m ↔ r8 u o m))
    (eH : ∀ x, q = .evH x → bH' x = bH x) (e8 : ∀ x, q = .ev8 x → b8' x = b8 x)
    (ep : ∀ u o m, q = .sign u o m ∨ (q.isEval ∧ r8 u o m) → hp' u (ω.R u (o, m), m) = hp u (ω.R u (o, m), m)) :
    gen A mk ω rB' rH' r8' bH' b8' hp' q = gen A mk ω rB rH r8 bH b8 hp q := by
  cases q with
  | pub u => rfl
  | sign u o m => simp only [gen, ep u o m (Or.inl rfl)]
  | corrupt u => rfl
  | evH x =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hH i (by rw [k])) (fun _ _ => rfl) (eH x rfl)
  | ev8 x =>
    simp only [gen]; congr 1
    refine ovr_congr (fun i => and_congr_left fun k => exists_congr fun o => and_congr_right fun e =>
      h8 _ _ _ (by rw [e, ← k])) ?_ (e8 x rfl)
    rintro ⟨u, r, m⟩ ⟨⟨o, e, b⟩, -⟩
    dsimp only at e b ⊢
    subst e
    exact ep u o m (Or.inr ⟨rfl, b⟩)
  | b11 s =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hB i (.inl (by rw [k]))) (fun _ _ => rfl) rfl
  | b9 s =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hB i (.inr (.inl (by rw [k])))) (fun _ _ => rfl) rfl
  | b12 s =>
    simp only [gen]; congr 1
    exact ovr_congr (fun i => and_congr_left fun k => hB i (.inr (.inr (by rw [k])))) (fun _ _ => rfl) rfl

theorem hon_at {ω : Oq t Q} (g : Good A ω.1) (u o m) :
    (psi0 A mk ω).1.H8 (pt8 A ω.1 (u, ω.1.R u (o, m), m)) = ω.2.Hp u (ω.1.R u (o, m), m) :=
  ovr_at (Rel := hon A ω.1) (val := fun i => ω.2.Hp i.1 i.2) (bg := ω.1.H8) (i := (u, ω.1.R u (o, m), m))
    ⟨⟨o, rfl, trivial⟩, rfl⟩ fun i' h => by
      have := h.2
      simp only [pt8, Prod.mk.injEq] at this
      exact Prod.ext (g.2.2.2.1 this.1) (Prod.ext this.2.1 this.2.2.2)
theorem psi0_real {ω : Oq t Q} (g : Good A ω.1) (θ q) :
    real A mk (psi0 A mk ω).1.world q = ans0 A mk ω θ q := by
  have p : ∀ u, (psi0 A mk ω).1.world.P u = ω.1.p u := wP A mk g []
  have s : ∀ u, (psi0 A mk ω).1.world.S u = ω.1.S u := wS A mk g []
  have r : ∀ u, (psi0 A mk ω).1.world.R u = ω.1.R u := wR A mk g []
  have v : ∀ u, tabW A mk (psi0 A mk ω).1.world u = ω.1.V u := wV A mk g []
  cases q with
  | pub u => simp only [real, ans0, gen, p, s, v]
  | sign u o m =>
    simp only [real, ans0, gen, p, s, v, r]
    have : (psi0 A mk ω).1.world.H8 (ω.1.p u, ω.1.R u (o, m), ω.1.V u A.top, m) = _ := hon_at A mk g u o m
    rw [this]
  | corrupt u => rfl
  | ev8 x => rfl
  | _ => simp only [real, ans0, gen, true_and]; rfl
theorem psi0_inj {ω ω' : Oq t Q} (g : Good A ω.1) (g' : Good A ω'.1) (h : psi0 A mk ω = psi0 A mk ω') :
    ω = ω' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have n8 : ∀ ω : Om t Q, h8 A ω [] = ω.H8 := fun ω => funext fun x => ovr_off fun i k => by
    simpa [lst] using k.1
  have e : ({ω.1 with H8 := ω'.1.H8} : Om t Q) = ω'.1 := by
    refine psi_inj A mk (ω := {ω.1 with H8 := ω'.1.H8}) g g' [] ?_
    exact Om.ext (congrArg Om.seed h1 :) (congrArg Om.B11 h1 :) (congrArg Om.B9 h1 :) (congrArg Om.B12 h1 :)
      (congrArg Om.H h1 :) ((n8 _).trans (n8 ω'.1).symm) (congrArg Om.k1 h1 :) (congrArg Om.k2 h1 :)
      (congrArg Om.p h1 :) (congrArg Om.S h1 :) (congrArg Om.R h1 :) (congrArg Om.V h1 :) (congrArg Om.L h1 :)
  have eR : ω.1.R = ω'.1.R := (congrArg Om.R e :)
  have ep : pt8 A ω.1 = pt8 A ω'.1 := (congrArg (pt8 A) e :)
  have eh : hon A ω.1 = hon A ω'.1 := (congrArg (hon A) e :)
  have a := congrArg Om.H8 h1
  have b := congrArg Ex.Hp h2
  have e8 : ω.1.H8 = ω'.1.H8 := by
    simp only [psi0, ← eh] at a
    refine ovr_bg a ?_
    rintro i _ ⟨⟨o, k, -⟩, rfl⟩
    have := congrFun (congrFun b i.1) i.2
    simp only [psi0, ← eR, ← ep] at this
    rwa [if_pos ⟨o, k⟩, if_pos ⟨o, k⟩] at this
  refine Prod.ext (by rw [← e, ← e8]) (Ex.ext ?_ (congrArg Ex.cH h2 :) (congrArg Ex.c8 h2 :))
  funext u y
  by_cases k : ∃ o, ω.1.R u (o, y.2) = y.1
  · obtain ⟨r, m⟩ := y
    obtain ⟨o, k⟩ := k
    dsimp only at k
    subst k
    rw [← hon_at A mk g, a, ep, eR, hon_at A mk g']
  · have := congrFun (congrFun b u) y
    simp only [psi0, ← eR] at this
    rwa [if_neg k, if_neg k] at this
theorem ans01 {ω : Oq t Q} (g : Good A ω.1) {θ q} (h : ¬ S1 ω θ q) :
    ans0 A mk ω θ q = ans1 A mk ω θ q := by
  refine gen_rel A mk _ q (fun u k => ?_) (fun _ _ => Iff.rfl) (fun u o m k => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_contra z
    rcases k with k | k | k
    · exact h (.inl ⟨u, z, k⟩)
    · exact h (.inr (.inl ⟨u, z, k⟩))
    · exact h (.inr (.inr (.inl ⟨u, z, k⟩)))
  · refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_contra z
    exact h (.inr (.inr (.inr ⟨(u, o, m), not_or.1 z, g.2.2.2.1, _, k⟩)))
theorem asked_suf {α β : Type} {θ : List (α × β)} {q} (h : asked θ q) : ∃ η a, (q, a) :: η <:+ θ := by
  obtain ⟨a, h⟩ := h
  obtain ⟨s, r, rfl⟩ := List.append_of_mem h
  exact ⟨r, a, List.suffix_append _ _⟩
theorem asked_up {α β : Type} {η θ : List (α × β)} {q} (s : η <:+ θ) (h : asked η q) : asked θ q :=
  h.imp fun _ k => s.subset k
theorem suf_tail {α : Type} {e : α} {η θ : List α} (s : e :: η <:+ θ) : η <:+ θ :=
  (List.suffix_cons _ _).trans s
theorem win_E1 {ω : Oq t Q} (g : Good A ω.1) {θ : Hist t} (h : Win A mk (psi0 A mk ω).1.world θ)
    (hQ : InQ Q θ) (cl : Clean (S1 ω) θ) : E1 A mk ω.1 θ := by
  have p : ∀ u, (psi0 A mk ω).1.world.P u = ω.1.p u := wP A mk g []
  have s : ∀ u, (psi0 A mk ω).1.world.S u = ω.1.S u := wS A mk g []
  have v : ∀ u, tabW A mk (psi0 A mk ω).1.world u = ω.1.V u := wV A mk g []
  have eH : (psi0 A mk ω).1.world.H = allH A mk ω.1 := by simp only [allH, true_and]; rfl
  obtain ⟨u, m, hc, hs, h⟩ := h
  simp only [p, s, v, eH] at h
  refine ⟨g, hQ, u, m, hc, h.imp id fun ⟨r, a, d⟩ => ⟨r, a, ?_⟩⟩
  have e : (psi0 A mk ω).1.world.H8 (ω.1.p u, r, ω.1.V u A.top, m) = ω.1.H8 (ω.1.p u, r, ω.1.V u A.top, m) := by
    refine ovr_off (Rel := hon A ω.1) (val := fun i => ω.2.Hp i.1 i.2) (bg := ω.1.H8) ?_
    rintro ⟨u', r', m'⟩ ⟨⟨o, k, -⟩, e⟩
    simp only [pt8, Prod.mk.injEq] at e k
    obtain ⟨e1, rfl, -, rfl⟩ := e
    obtain rfl := g.2.2.2.1 e1
    obtain ⟨η, b, sf⟩ := asked_suf a
    exact cl η _ b sf (.inr (.inr (.inr ⟨(u', o, m'), ⟨fun c => hc (asked_up (suf_tail sf) c),
      fun c => hs o (asked_up (suf_tail sf) c)⟩, g.2.2.2.1, _, by rw [← k]⟩)))
  rwa [e] at d

section lists
variable (R : t.U → t.O × t.M → t.R)
theorem stp_cases (θ : Hist t) (u l q) :
    (stp R θ u l q = l ∧ (cor θ u ∨ ∀ o m, q ≠ .sign u o m)) ∨
    ∃ o m, q = .sign u o m ∧ ¬ cor θ u ∧ stp R θ u l q = ins l (R u (o, m), m) := by
  cases q with
  | sign u' o m =>
    by_cases k : u' = u ∧ ¬ cor θ u
    · right; obtain ⟨rfl, k⟩ := k; exact ⟨o, m, rfl, k, by simp [stp, k]⟩
    · left; refine ⟨by simp only [stp, if_neg k], ?_⟩
      by_cases c : cor θ u
      · exact Or.inl c
      · right; intro o' m' e; injection e with e; exact k ⟨e, c⟩
  | _ => left; exact ⟨rfl, Or.inr (by simp)⟩
theorem stp_ev (θ : Hist t) (u l) {q : Qry t} (h : q.isEval) : stp R θ u l q = l := by
  cases q <;> first | rfl | simp [Qry.isEval] at h
theorem R1 (θ : Hist t) (u) : (lstR R θ u).Nodup := by
  induction θ with
  | nil => simp [lstR]
  | cons e θ ih =>
    rw [lstR]
    rcases stp_cases R θ u (lstR R θ u) e.1 with ⟨h, -⟩ | ⟨o, m, -, -, h⟩ <;> rw [h]
    · exact ih
    · exact ins_nodup _ ih
theorem lst_r_prefix {η θ : Hist t} (h : η <:+ θ) (u) :
    lstR R η u <+: lstR R θ u ∧ (cor η u → lstR R θ u = lstR R η u) := by
  obtain ⟨s, rfl⟩ := h
  induction s with
  | nil => exact ⟨List.prefix_rfl, fun _ => rfl⟩
  | cons e s ih =>
    rw [List.cons_append, lstR]
    rcases stp_cases R (s ++ η) u (lstR R (s ++ η) u) e.1 with ⟨h, -⟩ | ⟨o, m, -, c, h⟩ <;> rw [h]
    · exact ih
    · exact ⟨ih.1.trans (ins_pre _ _), fun k => absurd (asked_up (List.suffix_append _ _) k) c⟩
theorem lst_r_mem_signed (θ : Hist t) (u y) (h : y ∈ lstR R θ u) : ∃ o, y.1 = R u (o, y.2) ∧ asked θ (.sign u o y.2) := by
  induction θ with
  | nil => simp [lstR] at h
  | cons e θ ih =>
    have ih' : y ∈ lstR R θ u → ∃ o, y.1 = R u (o, y.2) ∧ asked (e :: θ) (.sign u o y.2) :=
      fun h => (ih h).imp fun o k => ⟨k.1, asked_up (List.suffix_cons _ _) k.2⟩
    rw [lstR] at h
    rcases stp_cases R θ u (lstR R θ u) e.1 with ⟨k, -⟩ | ⟨o, m, a, -, k⟩ <;> rw [k] at h
    · exact ih' h
    · rcases (mem_ins _ _ _).1 h with h | rfl
      · exact ih' h
      · exact ⟨o, rfl, by rw [asked_cons]; exact Or.inl a⟩
theorem signed_mem_lst_r (θ : Hist t) {u o m} (c : ¬ cor θ u) (h : asked θ (.sign u o m)) :
    (R u (o, m), m) ∈ lstR R θ u := by
  obtain ⟨η, a, s⟩ := asked_suf h
  apply (lst_r_prefix R s u).1.subset
  have : ¬ cor η u := fun k => c (asked_up (suf_tail s) k)
  simp [lstR, stp, this, mem_ins]
theorem lst_r_length_le [Finite t.O] [Finite t.M] {θ : Hist t} (hB : InQ Q θ) (u) : (lstR R θ u).length ≤ Q := by
  refine le_trans ?_ (hB u)
  refine le_trans ?_ (Set.ncard_image_le (f := fun x : t.O × t.M => (R u x, x.2)))
  rw [← List.toFinset_card_of_nodup (R1 R θ u), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun y hy => ?_) ((Set.toFinite _).image _)
  obtain ⟨o, a, b⟩ := lst_r_mem_signed R θ u y (by simpa using hy)
  exact ⟨(o, y.2), b, Prod.ext a.symm rfl⟩
end lists

theorem hpl_at (ω : Oq t Q) {l u} (nd : (l u).Nodup) {j : Fin Q} {y} (h : (l u)[j.1]? = some y) :
    hpl ω l u y = ω.1.L u j := ovr_at h fun _ k => Fin.ext (get_inj nd k h)
theorem hpl_eq (ω : Oq t Q) {η f : Hist t} (s : η <:+ f) {u o m} (h : sgd η u o m) :
    hpl ω (lstR ω.1.R f) u (ω.1.R u (o, m), m) = hpl ω (lstR ω.1.R η) u (ω.1.R u (o, m), m) := by
  by_cases c : cor η u
  · simp only [hpl, (lst_r_prefix _ s u).2 c]
  · obtain ⟨i, b⟩ := List.getElem?_of_mem (signed_mem_lst_r ω.1.R η c (h.resolve_left c))
    refine ovr_congr (fun j => ⟨fun a => ?_, pre_get (lst_r_prefix _ s u).1⟩) (fun _ _ => rfl) rfl
    rwa [get_inj (R1 _ f u) a (pre_get (lst_r_prefix _ s u).1 b)]
theorem phi_inj (f : Hist t) : Injective (phi (Q := Q) f) := fun ω ω' h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have eR : ω.1.R = ω'.1.R := (congrArg Om.R h1 :)
  have a := congrArg Om.L h1
  have b : hpl ω (lstR ω.1.R f) = hpl ω' (lstR ω'.1.R f) := (congrArg Ex.Hp h2 :)
  simp only [phi, ← eR] at a b
  refine Prod.ext (Om.ext (congrArg Om.seed h1 :) (congrArg Om.B11 h1 :) (congrArg Om.B9 h1 :)
    (congrArg Om.B12 h1 :) (congrArg Om.H h1 :) (congrArg Om.H8 h1 :) (congrArg Om.k1 h1 :) (congrArg Om.k2 h1 :)
    (congrArg Om.p h1 :) (congrArg Om.S h1 :) eR (congrArg Om.V h1 :) ?_)
    (Ex.ext ?_ (congrArg Ex.cH h2 :) (congrArg Ex.c8 h2 :))
  · funext u j
    cases k : (lstR ω.1.R f u)[j.1]? with
    | none => simpa only [k] using congrFun (congrFun a u) j
    | some y => rw [← hpl_at ω (R1 _ f u) k, b, hpl_at ω' (R1 _ f u) k]
  · funext u
    refine ovr_bg (congrFun b u) fun j y k => ?_
    simpa only [k] using congrFun (congrFun a u) j
theorem gen_L (ω : Om t Q) (L : t.U → Fin Q → t.Out) {rB rH r8 bH b8 hp} (q : Qry t) :
    gen A mk {ω with L := L} rB rH r8 bH b8 hp q = gen A mk ω rB rH r8 bH b8 hp q := by cases q <;> rfl
theorem phi_ans_ask (ω : Oq t Q) {f θ : Hist t} {q a} (s : (q, a) :: θ <:+ f) :
    ans1 A mk (phi f ω) θ q = ansL A mk ω θ q := by
  refine (gen_L A mk ω.1 _ q).trans (gen_rel A mk _ q (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun u o m k => ?_)
  refine hpl_eq ω s ?_
  rcases k with k | ⟨-, k⟩
  · exact .inr ((asked_cons _ _ _).2 (.inl k))
  · exact k.imp (asked_up (List.suffix_cons _ _)) (asked_up (List.suffix_cons _ _))
theorem phi_ans_ev (ω : Oq t Q) {f θ : Hist t} {q : Qry t} (s : θ <:+ f) (ev : q.isEval) :
    ans1 A mk (phi f ω) θ q = ansL A mk ω θ q := by
  refine (gen_L A mk ω.1 _ q).trans (gen_rel A mk _ q (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun u o m k => ?_)
  simp only [stp_ev _ _ _ _ ev]
  rcases k with k | ⟨-, k⟩
  · simp [k, Qry.isEval] at ev
  · exact hpl_eq ω s k
theorem phi_E1 (ω : Oq t Q) (f θ) : E1 A mk (phi f ω).1 θ ↔ E1 A mk ω.1 θ := Iff.rfl
end HashSigs.RandomFunctionGame
