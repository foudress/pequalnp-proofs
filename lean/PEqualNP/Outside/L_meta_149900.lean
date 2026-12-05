import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149900_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149900_aux

theorem PEqualNP.Outside.L_meta_149900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423944252698066858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149900_aux.witness, PEqualNP.Outside.L_meta_149900_aux.basis, by decide, ?_⟩
  decide +kernel
