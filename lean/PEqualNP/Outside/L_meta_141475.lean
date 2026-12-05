import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141475_aux

theorem PEqualNP.Outside.L_meta_141475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709507172169591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141475_aux.witness, PEqualNP.Outside.L_meta_141475_aux.basis, by decide, ?_⟩
  decide +kernel
