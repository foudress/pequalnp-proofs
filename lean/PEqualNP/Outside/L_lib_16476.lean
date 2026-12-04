import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16476_aux

theorem PEqualNP.Outside.L_lib_16476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18430043046121290547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16476_aux.witness, PEqualNP.Outside.L_lib_16476_aux.basis, by decide, ?_⟩
  decide +kernel
