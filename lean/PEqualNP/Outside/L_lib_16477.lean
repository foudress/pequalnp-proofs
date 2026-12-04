import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16477_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16477_aux

theorem PEqualNP.Outside.L_lib_16477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446176784981281821 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16477_aux.witness, PEqualNP.Outside.L_lib_16477_aux.basis, by decide, ?_⟩
  decide +kernel
