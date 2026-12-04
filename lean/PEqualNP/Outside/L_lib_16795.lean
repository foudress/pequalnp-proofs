import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16795_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16795_aux

theorem PEqualNP.Outside.L_lib_16795 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13473286818271113456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16795_aux.witness, PEqualNP.Outside.L_lib_16795_aux.basis, by decide, ?_⟩
  decide +kernel
