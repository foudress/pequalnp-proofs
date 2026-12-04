import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16542_aux

theorem PEqualNP.Outside.L_lib_16542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378345435058258129 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16542_aux.witness, PEqualNP.Outside.L_lib_16542_aux.basis, by decide, ?_⟩
  decide +kernel
