import Front202G00
import Front202G01
import Front202G02
import Front202G03
import Front202G04
import Front202G05
import Front202G06
import Front202G07
import Front202G08
import Front202G09
import Front202G10
import Front202G11
import Front202G12
import Front202G13
import Front202G14
import Front202G15
import Front202G16
import Front202G17
import Front202G18
import Front202G19
import Front202G20
import Front202G21
import Front202G22
import Front202G23
import Front202G24
namespace Front202
set_option maxRecDepth 60000
def catalogue := SumnerCatalogue90.catalogue ++ (MeanCatalogue202.catalogue ++ ((((Front202G00.entries ++ (Front202G01.entries ++ Front202G02.entries)) ++ (Front202G03.entries ++ (Front202G04.entries ++ Front202G05.entries))) ++ ((Front202G06.entries ++ (Front202G07.entries ++ Front202G08.entries)) ++ (Front202G09.entries ++ (Front202G10.entries ++ Front202G11.entries)))) ++ (((Front202G12.entries ++ (Front202G13.entries ++ Front202G14.entries)) ++ (Front202G15.entries ++ (Front202G16.entries ++ Front202G17.entries))) ++ ((Front202G18.entries ++ (Front202G19.entries ++ Front202G20.entries)) ++ ((Front202G21.entries ++ Front202G22.entries) ++ (Front202G23.entries ++ Front202G24.entries))))))
theorem complete : Covers catalogue := join old719 (join old1746 (join (join (join (join Front202G00.complete (join Front202G01.complete Front202G02.complete)) (join Front202G03.complete (join Front202G04.complete Front202G05.complete))) (join (join Front202G06.complete (join Front202G07.complete Front202G08.complete)) (join Front202G09.complete (join Front202G10.complete Front202G11.complete)))) (join (join (join Front202G12.complete (join Front202G13.complete Front202G14.complete)) (join Front202G15.complete (join Front202G16.complete Front202G17.complete))) (join (join Front202G18.complete (join Front202G19.complete Front202G20.complete)) (join (join Front202G21.complete Front202G22.complete) (join Front202G23.complete Front202G24.complete))))))
theorem size : catalogue.length = 3337 := by decide
#print axioms complete
#print axioms size
end Front202
