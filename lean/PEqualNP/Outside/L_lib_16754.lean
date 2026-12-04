import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16754_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16754_aux

theorem PEqualNP.Outside.L_lib_16754 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489266049516834864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16754_aux.witness, PEqualNP.Outside.L_lib_16754_aux.basis, by decide, ?_⟩
  decide +kernel
