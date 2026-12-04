import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17153_aux

theorem PEqualNP.Outside.L_lib_17153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2286888150834645128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17153_aux.witness, PEqualNP.Outside.L_lib_17153_aux.basis, by decide, ?_⟩
  decide +kernel
