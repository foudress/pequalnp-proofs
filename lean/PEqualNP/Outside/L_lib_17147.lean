import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17147_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17147_aux

theorem PEqualNP.Outside.L_lib_17147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422159718096630004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17147_aux.witness, PEqualNP.Outside.L_lib_17147_aux.basis, by decide, ?_⟩
  decide +kernel
