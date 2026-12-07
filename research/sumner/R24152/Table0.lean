import Entry
import SameConclusion
namespace Sumner.Round52
def row0 : Entry where
  arity := 5
  key := Sumner.SixAudit.key0
  tag := ([(0,1), (0,1), (0,1), (0,1), (0,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key0 (Or.inl Sumner.SixAudit.covered0) e p fit
def row1 : Entry where
  arity := 5
  key := Sumner.SixAudit.key2
  tag := ([(0,1), (0,1), (0,1), (0,1), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key2 (Or.inl Sumner.SixAudit.covered2) e p fit
def row2 : Entry where
  arity := 5
  key := Sumner.SixAudit.key4
  tag := ([(0,1), (0,1), (0,1), (0,1), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key4 (Or.inl Sumner.SixAudit.covered4) e p fit
def row3 : Entry where
  arity := 5
  key := Sumner.SixAudit.key6
  tag := ([(0,1), (0,1), (0,1), (0,2), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key6 (Or.inl Sumner.SixAudit.covered6) e p fit
def row4 : Entry where
  arity := 4
  key := Sumner.SixAudit.key8
  tag := ([(0,1), (0,1), (0,1), (0,3)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key8 (Or.inl Sumner.SixAudit.covered8) e p fit
def row5 : Entry where
  arity := 5
  key := Sumner.SixAudit.key10
  tag := ([(0,1), (0,1), (0,1), (1,0), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key10 (Or.inl Sumner.SixAudit.covered10) e p fit
def row6 : Entry where
  arity := 5
  key := Sumner.SixAudit.key12
  tag := ([(0,1), (0,1), (0,1), (1,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key12 (Or.inl Sumner.SixAudit.covered12) e p fit
def row7 : Entry where
  arity := 4
  key := Sumner.SixAudit.key14
  tag := ([(0,1), (0,1), (0,1), (1,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key14 (Or.inl Sumner.SixAudit.covered14) e p fit
def row8 : Entry where
  arity := 4
  key := Sumner.SixAudit.key16
  tag := ([(0,1), (0,1), (0,1), (2,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key16 (Or.inl Sumner.SixAudit.covered16) e p fit
def row9 : Entry where
  arity := 4
  key := Sumner.SixAudit.key18
  tag := ([(0,1), (0,1), (0,1), (3,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key18 (Or.inl Sumner.SixAudit.covered18) e p fit
def row10 : Entry where
  arity := 4
  key := Sumner.SixAudit.key20
  tag := ([(0,1), (0,1), (0,2), (0,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key20 (Or.inl Sumner.SixAudit.covered20) e p fit
def row11 : Entry where
  arity := 5
  key := Sumner.SixAudit.p0r0
  tag := ([(0,1), (0,1), (0,2), (1,0), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p0r0 Sumner.SixAudit.cover_p0r0 e p fit
def row12 : Entry where
  arity := 4
  key := Sumner.SixAudit.key22
  tag := ([(0,1), (0,1), (0,2), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key22 (Or.inl Sumner.SixAudit.covered22) e p fit
def row13 : Entry where
  arity := 4
  key := Sumner.SixAudit.key24
  tag := ([(0,1), (0,1), (0,2), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key24 (Or.inl Sumner.SixAudit.covered24) e p fit
def row14 : Entry where
  arity := 4
  key := Sumner.SixAudit.key26
  tag := ([(0,1), (0,1), (0,3), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key26 (Or.inl Sumner.SixAudit.covered26) e p fit
def row15 : Entry where
  arity := 3
  key := Sumner.SixAudit.key28
  tag := ([(0,1), (0,1), (0,4)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key28 (Or.inl Sumner.SixAudit.covered28) e p fit
end Sumner.Round52
