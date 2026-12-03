import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132436_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 2]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132436_aux

theorem PEqualNP.Outside.L_meta_132436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148804316876292288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132436_aux.witness (by decide +kernel)
