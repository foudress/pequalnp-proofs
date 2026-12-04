import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17169_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 9]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17169_aux

theorem PEqualNP.Outside.L_lib_17169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66445602231965156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17169_aux.witness, PEqualNP.Outside.L_lib_17169_aux.basis, by decide, ?_⟩
  decide +kernel
