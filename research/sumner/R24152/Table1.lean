import Entry
import SameConclusion
namespace Sumner.Round52
def row16 : Entry where
  arity := 5
  key := Sumner.Round48.key0_0
  tag := ([(0,1), (0,1), (1,0), (1,0), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round48.embeds_key0_0 hW T hT hO hV t hc hk hs parent adj e p fit
def row17 : Entry where
  arity := 5
  key := Sumner.SixAudit.p0r1
  tag := ([(0,1), (0,1), (1,0), (1,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p0r1 Sumner.SixAudit.cover_p0r1 e p fit
def row18 : Entry where
  arity := 4
  key := Sumner.SixAudit.key30
  tag := ([(0,1), (0,1), (1,0), (1,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key30 (Or.inl Sumner.SixAudit.covered30) e p fit
def row19 : Entry where
  arity := 4
  key := Sumner.SixAudit.key32
  tag := ([(0,1), (0,1), (1,0), (2,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key32 (Or.inl Sumner.SixAudit.covered32) e p fit
def row20 : Entry where
  arity := 4
  key := Sumner.SixAudit.key34
  tag := ([(0,1), (0,1), (1,0), (3,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key34 (Or.inl Sumner.SixAudit.covered34) e p fit
def row21 : Entry where
  arity := 4
  key := Sumner.SixAudit.key36
  tag := ([(0,1), (0,1), (1,1), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key36 (Or.inl Sumner.SixAudit.covered36) e p fit
def row22 : Entry where
  arity := 4
  key := Sumner.SixAudit.key38
  tag := ([(0,1), (0,1), (1,1), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key38 (Or.inl Sumner.SixAudit.covered38) e p fit
def row23 : Entry where
  arity := 3
  key := Sumner.SixAudit.key40
  tag := ([(0,1), (0,1), (1,3)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key40 (Or.inl Sumner.SixAudit.covered40) e p fit
def row24 : Entry where
  arity := 4
  key := Sumner.Round48.mix0_0
  tag := ([(0,1), (0,1), (2,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round50.embeds_same_0_0 hW T hT hO hV t hc hk hs parent adj e p fit hn cap
def row25 : Entry where
  arity := 3
  key := Sumner.SixAudit.key42
  tag := ([(0,1), (0,1), (2,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key42 (Or.inl Sumner.SixAudit.covered42) e p fit
def row26 : Entry where
  arity := 3
  key := Sumner.SixAudit.key44
  tag := ([(0,1), (0,1), (3,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key44 (Or.inl Sumner.SixAudit.covered44) e p fit
def row27 : Entry where
  arity := 3
  key := Sumner.SixAudit.key46
  tag := ([(0,1), (0,1), (4,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key46 (Or.inl Sumner.SixAudit.covered46) e p fit
def row28 : Entry where
  arity := 4
  key := Sumner.Round48.mix1_0
  tag := ([(0,1), (0,2), (0,2), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round50.embeds_same_1_0 hW T hT hO hV t hc hk hs parent adj e p fit hn cap
def row29 : Entry where
  arity := 3
  key := Sumner.SixAudit.key48
  tag := ([(0,1), (0,2), (0,3)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key48 (Or.inl Sumner.SixAudit.covered48) e p fit
def row30 : Entry where
  arity := 5
  key := Sumner.SixAudit.key13
  tag := ([(0,1), (0,2), (1,0), (1,0), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key13 (Or.inl Sumner.SixAudit.covered13) e p fit
def row31 : Entry where
  arity := 4
  key := Sumner.SixAudit.key50
  tag := ([(0,1), (0,2), (1,0), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key50 (Or.inl Sumner.SixAudit.covered50) e p fit
end Sumner.Round52
