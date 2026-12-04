import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [4, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139386_aux

theorem PEqualNP.Outside.L_meta_139386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674533894045888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139386_aux.witness, PEqualNP.Outside.L_meta_139386_aux.basis, by decide, ?_⟩
  decide +kernel
