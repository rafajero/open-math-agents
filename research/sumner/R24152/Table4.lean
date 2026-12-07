import Entry
import SameConclusion
namespace Sumner.Round52
def row64 : Entry where
  arity := 3
  key := Sumner.SixAudit.p6r0
  tag := ([(0,2), (0,2), (0,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p6r0 Sumner.SixAudit.cover_p6r0 e p fit
def row65 : Entry where
  arity := 4
  key := Sumner.Round48.mix0_1
  tag := ([(0,2), (0,2), (1,0), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round50.embeds_same_0_1 hW T hT hO hV t hc hk hs parent adj e p fit hn cap
def row66 : Entry where
  arity := 3
  key := Sumner.SixAudit.p7r0
  tag := ([(0,2), (0,2), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p7r0 Sumner.SixAudit.cover_p7r0 e p fit
def row67 : Entry where
  arity := 3
  key := Sumner.SixAudit.p8r0
  tag := ([(0,2), (0,2), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p8r0 Sumner.SixAudit.cover_p8r0 e p fit
def row68 : Entry where
  arity := 3
  key := Sumner.Round48.key2_1
  tag := ([(0,2), (0,3), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round48.embeds_key2_1 hW T hT hO hV t hc hk hs parent adj e p fit
def row69 : Entry where
  arity := 2
  key := Sumner.SixAudit.key84
  tag := ([(0,2), (0,4)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key84 (Or.inl Sumner.SixAudit.covered84) e p fit
def row70 : Entry where
  arity := 5
  key := Sumner.SixAudit.key5
  tag := ([(0,2), (1,0), (1,0), (1,0), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key5 (Or.inl Sumner.SixAudit.covered5) e p fit
def row71 : Entry where
  arity := 4
  key := Sumner.SixAudit.key39
  tag := ([(0,2), (1,0), (1,0), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key39 (Or.inl Sumner.SixAudit.covered39) e p fit
def row72 : Entry where
  arity := 4
  key := Sumner.SixAudit.key25
  tag := ([(0,2), (1,0), (1,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key25 (Or.inl Sumner.SixAudit.covered25) e p fit
def row73 : Entry where
  arity := 3
  key := Sumner.SixAudit.p5r1
  tag := ([(0,2), (1,0), (1,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p5r1 Sumner.SixAudit.cover_p5r1 e p fit
def row74 : Entry where
  arity := 3
  key := Sumner.SixAudit.key75
  tag := ([(0,2), (1,0), (2,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key75 (Or.inl Sumner.SixAudit.covered75) e p fit
def row75 : Entry where
  arity := 3
  key := Sumner.Round48.key1_1
  tag := ([(0,2), (1,0), (3,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round48.embeds_key1_1 hW T hT hO hV t hc hk hs parent adj e p fit
def row76 : Entry where
  arity := 3
  key := Sumner.SixAudit.key86
  tag := ([(0,2), (1,1), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key86 (Or.inl Sumner.SixAudit.covered86) e p fit
def row77 : Entry where
  arity := 3
  key := Sumner.SixAudit.p9r0
  tag := ([(0,2), (1,1), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p9r0 Sumner.SixAudit.cover_p9r0 e p fit
def row78 : Entry where
  arity := 2
  key := Sumner.Round48.key4_0
  tag := ([(0,2), (1,3)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round48.embeds_key4_0 hW T hT hO hV t hc hk hs parent adj e p fit
def row79 : Entry where
  arity := 3
  key := Sumner.SixAudit.p8r1
  tag := ([(0,2), (2,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p8r1 Sumner.SixAudit.cover_p8r1 e p fit
end Sumner.Round52
