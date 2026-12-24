import Vrf.Transparency.Proof.Bytes.System
import Vrf.Math.Rounds.Main
/-! # The counts, and extraction -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Sound Rounds Rounds.Sys Function Nizk
open Fintype (card)
variable {cap : ℕ} {T T' : Tb cap} {h : ∀ long, Builds long} {D t cn : ℕ}

theorem verify_eq' (s π) : (system (cap := cap) h D t cn).verify s π = s.2.says.pubs.allM hashed >>= fun b =>
    if (jobOf (cap := cap) h D s).ok ∧ b then (jobOf h D s).F.verify (jobOf (cap := cap) h D s).s π else pure false := rfl
theorem form_verify (x : Item cap) (b) : x.F.verify x.s b = (x.F.decode b).elim (pure false) fun π => x.O.verify x.s { π with } := rfl
theorem allM_cons {α : Type} (f : α → Run cap Bool) (a l) : (a :: l).allM f = f a >>= fun b => if b then l.allM f else pure false := by
  rw [List.allM]; congr 1; funext b; cases b <;> rfl
theorem brief_all (l : List Pub) : Brief (l.allM (hashed (cap := cap))) (3 * l.length) := by
  induction l with
  | nil => exact .pure _ _
  | cons p l ih => rw [allM_cons]; exact (brief_hashed p).bind_le (fun _ => .ite ih (.pure _ _)) (by simp; omega)
theorem early_all (l : List Pub) : (l.allM (hashed (cap := cap))).Calls isLast 0 := by
  induction l with
  | nil => trivial
  | cons p l ih => rw [allM_cons]; exact zero_bind (zero_hashed p rfl rfl rfl) fun _ => .ite ih trivial
theorem can_all {l : List Pub} (c : Can T (l.allM hashed) true) : ∀ p ∈ l, Can T (hashed p) true := by
  induction l with
  | nil => nofun
  | cons p l ih =>
    rw [allM_cons] at c
    obtain ⟨b, a, c⟩ := can_bind.1 c
    cases b
    · cases c
    · exact List.forall_mem_cons.2 ⟨a, ih c⟩
theorem pubs_le (c : Claim) : c.says.pubs.length ≤ 2 := by cases c <;> simp [Claim.says, Says.pubs]
theorem card_E' (x : Item cap) : card x.S.E = 312 := card_E
theorem brief_verify (s π) : Brief ((system (cap := cap) h D t cn).verify s π) (most D) := by
  rw [verify_eq']
  refine (brief_all _).bind_le (b := 2 ^ 16 + 2240 * D) (fun b => ?_) (by have := pubs_le s.2; unfold most; omega)
  split
  swap
  · exact .pure _ _
  have k := kind s ‹_ ∧ _›.1
  rw [form_verify]
  cases (jobOf (cap := cap) h D s).F.decode π with
  | none => exact .pure _ _
  | some π =>
    refine (k.plain.fair.verify _).mono ?_
    have := k.cost.1
    rw [Item.width, card_E']; show _ + (_ + (jobOf (cap := cap) h D s).more + 7) ≤ _; omega
attribute [local irreducible] Ops.fake
theorem calls_fake {x : Item cap} (pl : x.Plain) (a) : (x.O.fake (x.F.faker cn) (x.s, a)).Calls (fun _ => true)
    (4 * x.S.width + card x.S.E + (x.cols + x.reqs + x.more + 7)) :=
  pl.fair.fake (x.F.faker cn) (fun σ π => show (x.O.labels σ π).Calls _ _ from (pl.fair.labels σ π).2) a
theorem lawful : Lawful := fun cap h D t cn => ⟨id, {
  refl := fun _ => ⟨rfl, rfl⟩
  start := fun _ => rfl
  plain := fun s π => (brief_verify s π).1
  guesses := fun _ _ => List.length_take_le ..
  verify := fun s π => (brief_verify s π).2.law
  prove := fun s w => Prog.Calls.law (by
    simp only [system]
    split
    swap
    · trivial
    have k := kind s ‹_ ∧ _›.1
    cases pick s.1 w with
    | none => trivial
    | some w =>
      refine .sample_bind fun c => (k.plain.proveTo ..).2.mono ?_
      have := k.cost.1
      rw [Item.width, card_E']; unfold most; omega)
  simulate := fun s u => Prog.Calls.law (by
    simp only [system]
    split
    swap
    · trivial
    have k := kind s ‹_ ∧ _›.1
    refine Prog.Calls.bind_le (b := 0) (calls_fake k.plain (jobOf h D s).L.blank) (fun _ => trivial) ?_
    have := k.cost.1
    rw [Item.width, card_E']; unfold most; omega) }⟩

/-- Each programmed point ends the chain of a simulated statement. -/
def Tips (h : ∀ long, Builds long) (D t cn : ℕ) (u : (system (cap := cap) h D t cn).σ) (l : List (Bool × Claim)) (T : Tb cap) : Prop :=
  ∀ z, (system h D t cn).set u z ≠ none → ∃ d i, z = .last d i ∧ ∃ s ∈ l, (jobOf (cap := cap) h D s).ok ∧ (jobOf h D s).Tip T d
theorem install_ne {x : Item cap} {p d z} (e : (x.F.faker cn).install p d z ≠ none) : ∃ i, z = .last d.1 i ∧ i < 2 ^ 32 := by
  cases z <;> try exact (e rfl).elim
  rename_i d' i
  by_cases c : d' = d.1 ∧ i < 2 ^ 32
  · exact ⟨i, by rw [c.1], c.2⟩
  · exact (e (if_neg c)).elim
theorem tips_sim {u l s r} (i : Tips h D t cn u l T) (c : Can T ((system h D t cn).simulate s u) r) : Tips h D t cn r.2 (s :: l) T := fun z hz => by
  simp only [system] at c
  split at c
  swap
  · cases c; obtain ⟨d, j, e, s, m, p⟩ := i z hz; exact ⟨d, j, e, s, .tail _ m, p⟩
  obtain ⟨m, c', rfl⟩ := can_bind.1 c
  by_cases o : (system h D t cn).set u z = none
  swap
  · obtain ⟨d, j, e, s, m, p⟩ := i z o; exact ⟨d, j, e, s, .tail _ m, p⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun k => hz (List.findSome?_eq_none_iff.2 fun x hx =>
    (List.mem_cons.1 hx).elim (fun e => e ▸ k) (List.findSome?_eq_none_iff.1 o x))
  obtain ⟨m', rfl, hw⟩ : ∃ m', m = some m' ∧ ((jobOf h D s).F.faker cn).install m'.plan m'.h z = some v := Option.bind_eq_some_iff.1 hv
  obtain ⟨j, rfl, -⟩ := install_ne (x := (jobOf h D s).toItem) (hw ▸ Option.some_ne_none _)
  exact ⟨_, _, rfl, s, .head _, ‹_ ∧ _›.1, Item.tip_of (fake_links c')⟩
theorem tips_same (n : ¬ (links cap).Clash T) {s s' d} (ok : (jobOf (cap := cap) h D s).ok) (ok' : (jobOf (cap := cap) h D s').ok)
    (a : (jobOf h D s).Tip T d) (a' : (jobOf h D s').Tip T d) : (system (cap := cap) h D t cn).same s s' := by
  obtain ⟨σ, f, st, b, a⟩ := a; obtain ⟨σ', f', st', b', a'⟩ := a'
  obtain ⟨rfl, -, e, -⟩ := Pt.first.inj (a.unique n a')
  exact ⟨(kind s ok).same n (kind s' ok') ((kind s ok).covers b) ((kind s' ok').covers b'), e⟩
theorem extracted (ex : KeysExact) (hD : D ≤ 2 ^ 16) {N L s b} (c : Checked (kit h D N).game (system h D t cn) (Tips h D t cn) L T s b)
    (few : (kit h D N).Few T) : ∃ w ∈ (system h D t cn).extract L s b, rel s w := by
  obtain ⟨u, l, i, new, r⟩ := c.run
  have quiet z (o : isLast z = false) : (system h D t cn).set u z = none := by_contra fun n => by
    obtain ⟨_, _, rfl, -⟩ := i z n; cases o
  rw [verify_eq', via_bind, via_same (o := isLast) (fun z k => by rw [System.patched, quiet z k]; rfl) (early_all _), look_bind] at r
  obtain ⟨y, a, r⟩ := Option.bind_eq_some_iff.1 r
  split at r
  swap
  · cases r
  obtain ⟨ok, rfl⟩ := ‹_ ∧ _›
  have k := kind s ok
  rw [form_verify] at r
  rcases e : (jobOf (cap := cap) h D s).F.decode b with _ | π <;> rw [e] at r
  · cases r
  replace r := apart k.plain.early (fun _ => trivial) c.tied.grows (set := (system h D t cn).set u) quiet (fun d j lk =>
    (zero_H (by_contra fun n => by
      obtain ⟨_, _, e, s', m, ok', p⟩ := i _ (Option.isSome_iff_ne_none.1 (Bool.not_eq_false _ ▸ n))
      cases e; exact new s' m (tips_same c.clear ok' ok p (Item.tip_of lk))) _).map) r
  obtain ⟨w, m, tr⟩ := yields (κ := kit h D N) (Nat.two_pow_pos _) k.plain (k.good ex hD) c.ready c.tied c.clear (fun l => c.open' ⟨few, l⟩)
    (decode_fit _ e).1 (decode_fit _ e).2 (fun st o => ⟨_, _, k, can_all ((Can.of_look a).mono c.tied.grows), k.covers o⟩) r
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨w', h'⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun b => decide (rel s b))).2
    ⟨_, List.mem_map_of_mem (f := fun y : _ × _ => (⟨_, (jobOf h D s).read (y.2 ∘ .inr)⟩ : Σ long, Keys2 long)) m', decide_eq_true (means s ok ex tr)⟩)
  exact ⟨w', Option.bind_eq_some_iff.2 ⟨π, e, h'⟩, of_decide_eq_true (List.find?_some (p := fun b => decide (rel s b)) h')⟩
theorem extracts (ex : KeysExact) : Extracts := by
  intro cap h D t cn hc hD G α RG E Y q n m fit
  have law := (lawful cap h D t cn).2
  have k := kit_fine (cap := cap) (h := h) ex hD (q + most D * n + most D * m)
  have ok := Kit.ok k hc
  have calls := law.ideal_calls true fit
  refine (pr_le_mark Rounds.lucky ok (by positivity) (by positivity) calls fun u r hr a => ?_).trans (le_of_eq ?_)
  · have tr : Traced (kit h D (q + most D * n + most D * m)).game (system h D t cn) (Tips h D t cn) (fun _ _ => True)
        fun _ T => ¬ (kit h D (q + most D * n + most D * m)).Few T :=
      { plain := law.plain
        start := fun z e => (e rfl).elim
        grow := fun u l T T' i g z hz => let ⟨d, j, e, s, m, o, p⟩ := i z hz; ⟨d, j, e, s, m, o, p.mono g⟩
        sim := fun _ _ _ _ _ => tips_sim
        keep := fun _ _ _ _ _ g => ⟨id, mt (Kit.Few.back g)⟩
        lied := fun _ _ _ _ _ _ => trivial
        failed := fun _ _ _ _ c no few => no (extracted ex hD c few) }
    exact ((traced ok.self ok.closed tr (Sys.good_start ok) Y u r hr).failed a).resolve_right
      (not_not.2 (count_run ok.self ok.closed (Kit.first_cell k.pos) calls u r hr))
  · simp only [bound, kit]; push_cast; ring
end Vrf.Transparency.Bytes
