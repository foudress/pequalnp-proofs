import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132420_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132420_aux

theorem PEqualNP.Outside.L_meta_132420 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522902275471236552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132420_aux.witness (by decide +kernel)
