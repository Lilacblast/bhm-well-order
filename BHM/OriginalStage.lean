import BHM.StageLift

namespace IHMS2.Marked
open Copies Spine Field Letter Link

variable {D : Registry} {E : Layout} {M : Rows} {T U : Sheet} {x y z r s h i j v k w t n m a b p d : Nat}

theorem sizePath (data : BSource M E.n E.len) (xp : x < E.n) (y : Nat) :
    support E (encode M) 1 x y ↔ x ≤ y ∧ y < x + E.len x := by
  have reg : regular (encode M) 1 x := by intro j _;simp [keys,key,encode]
  unfold support
  rw [encodePath]
  have bounds := data.sizes.bound x xp
  constructor
  · rintro ⟨_,u,l⟩
    refine ⟨pathLimit u,?_⟩
    rcases Nat.lt_or_ge y (x + E.len x) with d|d
    · exact d
    have m : x + E.len x ∈ path M 0 y := by simp [path];omega
    have on := insideRank u m (Nat.lt_add_of_pos_right bounds.1)
    exact False.elim (Nat.not_le_of_lt on (data.sizes.outside x xp (by omega)))
  rintro ⟨p,q⟩
  refine ⟨reg,keepRoot (by simp [path];omega) ?_,by omega⟩
  intro v g a
  exact data.sizes.inside x xp _ a (Nat.lt_of_le_of_lt (pathLimit g) q)

theorem rawSiblings (data : BSource M E.n E.len) (_pad : blank (encode M) E.m)
    (_pos : 0 < E.m) (l : x < y) (fit : y < E.n)
    (e : past (keys (encode M)) 1 x = past (keys (encode M)) 1 y) :
    ¬ Lex (body E (encode M) x) (body E (encode M) y) := by
  intro d
  have u : ChainPair M 0 x y := by
    unfold past at e;rw [encodePath,encodePath] at e
    exact ⟨by simp [path];omega,congrArg List.getLast? e⟩
  have a := u.rank (data.canon y fit 0)
  rw [data.base y fit,data.base x (Nat.lt_trans l fit)] at a
  exact Nat.ne_of_lt l a

theorem initialStage (data : BSource M E.n E.len) (pad : blank (encode M) E.m)
    (pos : 0 < E.m) (fit : r < E.n) (zero : M 0 r = 0) :
    Stage D E (encode M) a 1 r := by
  refine ⟨fun _ _ => trivial,fun _ _ => trivial,pad,fit,by omega,pos,⟨?_,?_⟩,
    fun _ _ _ p l d => rawSiblings data pad pos l p.2.2 d,
    fun _ _ _ => False.elim (by omega),fun _ _ _ => False.elim (by omega)⟩
  · intro j l
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)];exact congrArg num zero
  intro j l x u v _
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)]
  have d := data.sizes.inside r fit x u v
  rw [zero] at d
  exact fun e => Nat.ne_of_gt d (num.inj e)

#print axioms rawSiblings
#print axioms initialStage

theorem emptyDue (M : Rows) : Due D E (encode M) a h r := by
  intro w c p _ _ _ e;contradiction

theorem supportedAt (M : Rows) (fit : x < E.n) : support E (encode M) k x x :=
  ⟨fun _ _ => Nat.zero_lt_succ _,memLast _ _ _,fit⟩

theorem fromOriginal (data : BSource M E.n E.len) (pad : blank (encode M) E.m)
    (ph : 0 < h) (hi : h ≤ E.m) (fit : x < E.n) (supply : Available D E) (le : a ≤ s) :
    ∃ U b, Stage D E U b h x ∧ Fits E.m h s (env E (encode M) a) (env E U b) x := by
  have pos := Nat.lt_of_lt_of_le ph hi
  have orig : plain (encode M) := fun _ _ => trivial
  have stock : stocked (encode M) s := fun _ _ => trivial
  induction h with
  | zero => contradiction
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with e|e
    · subst h
      have u := supportedAt (k:=1) M fit
      have st := stamp (h:=0) (r:=x) orig stock
      have p := startRel u orig stock pad
      have sorted : Siblings E (encode M) x := by
        intro v z _ q l d;exact rawSiblings data pad pos l q.2.2 d
      refine ⟨_,s+1,⟨st.1,st.2,pad.moveBlank pos,fit,by omega,pos,p.1,
        startSiblings orig stock pad pos u.1 sorted,
        fun _ _ _ => False.elim (by omega),fun _ _ _ => False.elim (by omega)⟩,
        le,Nat.le_succ _,fun _ _ => rfl,p.2⟩
    obtain ⟨U,b,d,f⟩ := ih e (Nat.le_of_lt hi)
    have p := supportedAt (k:=h+1) M fit
    have u := inheritDue f d.high p (emptyDue (D:=D) _)
    have law := inheritLaw f hi p ((sourceLaw data pad e d.high).small (fun _ q => q.2.2))
    obtain ⟨t,l,c⟩ := supply U b h x d hi
    obtain ⟨g,y⟩ := d.lift hi (inheritRegular f hi p) law u c l
    exact ⟨_,_,g,f.raise y (nestedTree _ _) hi (freshTree stock)⟩

#print axioms fromOriginal

end IHMS2.Marked
