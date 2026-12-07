import Entry
import SameConclusion
namespace Sumner.Round52
def row32 : Entry where
  arity := 4
  key := Sumner.Round48.mix2_0
  tag := ([(0,1), (0,2), (1,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round49.embeds_balanced_0 hW T hT hO hV t hc hk hs parent adj e p fit hn cap
def row33 : Entry where
  arity := 3
  key := Sumner.SixAudit.key52
  tag := ([(0,1), (0,2), (1,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key52 (Or.inl Sumner.SixAudit.covered52) e p fit
def row34 : Entry where
  arity := 3
  key := Sumner.SixAudit.key54
  tag := ([(0,1), (0,2), (2,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key54 (Or.inl Sumner.SixAudit.covered54) e p fit
def row35 : Entry where
  arity := 3
  key := Sumner.SixAudit.key56
  tag := ([(0,1), (0,2), (3,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key56 (Or.inl Sumner.SixAudit.covered56) e p fit
def row36 : Entry where
  arity := 4
  key := Sumner.SixAudit.key35
  tag := ([(0,1), (0,3), (1,0), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key35 (Or.inl Sumner.SixAudit.covered35) e p fit
def row37 : Entry where
  arity := 3
  key := Sumner.SixAudit.key58
  tag := ([(0,1), (0,3), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key58 (Or.inl Sumner.SixAudit.covered58) e p fit
def row38 : Entry where
  arity := 3
  key := Sumner.Round48.key1_0
  tag := ([(0,1), (0,3), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.Round48.embeds_key1_0 hW T hT hO hV t hc hk hs parent adj e p fit
def row39 : Entry where
  arity := 3
  key := Sumner.SixAudit.key60
  tag := ([(0,1), (0,4), (1,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key60 (Or.inl Sumner.SixAudit.covered60) e p fit
def row40 : Entry where
  arity := 2
  key := Sumner.SixAudit.key62
  tag := ([(0,1), (0,5)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key62 (Or.inl Sumner.SixAudit.covered62) e p fit
def row41 : Entry where
  arity := 5
  key := Sumner.SixAudit.key11
  tag := ([(0,1), (1,0), (1,0), (1,0), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key11 (Or.inl Sumner.SixAudit.covered11) e p fit
def row42 : Entry where
  arity := 5
  key := Sumner.SixAudit.key7
  tag := ([(0,1), (1,0), (1,0), (1,0), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key7 (Or.inl Sumner.SixAudit.covered7) e p fit
def row43 : Entry where
  arity := 4
  key := Sumner.SixAudit.key33
  tag := ([(0,1), (1,0), (1,0), (1,2)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key33 (Or.inl Sumner.SixAudit.covered33) e p fit
def row44 : Entry where
  arity := 4
  key := Sumner.SixAudit.key31
  tag := ([(0,1), (1,0), (1,0), (2,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key31 (Or.inl Sumner.SixAudit.covered31) e p fit
def row45 : Entry where
  arity := 4
  key := Sumner.SixAudit.key27
  tag := ([(0,1), (1,0), (1,0), (3,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key27 (Or.inl Sumner.SixAudit.covered27) e p fit
def row46 : Entry where
  arity := 4
  key := Sumner.SixAudit.key64
  tag := ([(0,1), (1,0), (1,1), (1,1)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key64 (Or.inl Sumner.SixAudit.covered64) e p fit
def row47 : Entry where
  arity := 4
  key := Sumner.SixAudit.key51
  tag := ([(0,1), (1,0), (1,1), (2,0)] : List Mass)
  agrees := by decide +kernel
  solve := by
    intro W V _ _ _ _ D _ G _ n hW T _ hT hO hV t hc hk hs parent adj e p fit hn cap
    exact Sumner.SixAudit.embeds_profile hW T hT hO hV t hc hk hs parent adj Sumner.SixAudit.key51 (Or.inl Sumner.SixAudit.covered51) e p fit
end Sumner.Round52
