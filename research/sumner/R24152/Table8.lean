import Entry
import SameConclusion
namespace Sumner.Round52
def row128 : Entry where
  arity := 3
  key := Sumner.SixAudit.p6r1
  tag := ([(2,0), (2,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p6r1 Sumner.SixAudit.cover_p6r1 e p fit
def row129 : Entry where
  arity := 2
  key := Sumner.SixAudit.key89
  tag := ([(2,0), (2,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key89 (Or.inl Sumner.SixAudit.covered89) e p fit
def row130 : Entry where
  arity := 2
  key := Sumner.Round48.key4_1
  tag := ([(2,0), (3,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round48.embeds_key4_1 hW T hT hO hV t hc hk hs parent adj e p fit
def row131 : Entry where
  arity := 2
  key := Sumner.SixAudit.key85
  tag := ([(2,0), (4,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key85 (Or.inl Sumner.SixAudit.covered85) e p fit
def row132 : Entry where
  arity := 2
  key := Sumner.SixAudit.p11r1
  tag := ([(2,1), (2,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.p11r1 Sumner.SixAudit.cover_p11r1 e p fit
def row133 : Entry where
  arity := 2
  key := Sumner.SixAudit.key95
  tag := ([(2,1), (3,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key95 (Or.inl Sumner.SixAudit.covered95) e p fit
def row134 : Entry where
  arity := 2
  key := Sumner.Round51.triples_false_false
  tag := ([(3,0), (3,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round51.embeds_triples_false_false hW T hT hO hV t hc hk hs parent adj e p fit hn cap
end Sumner.Round52
