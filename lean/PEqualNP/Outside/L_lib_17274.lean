import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17274_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17274_aux

theorem PEqualNP.Outside.L_lib_17274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12255397254505154783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17274_aux.witness, PEqualNP.Outside.L_lib_17274_aux.basis, by decide, ?_⟩
  decide +kernel
