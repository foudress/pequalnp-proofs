import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148664_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148664_aux

theorem PEqualNP.Outside.L_meta_148664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363893280952611056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148664_aux.witness, PEqualNP.Outside.L_meta_148664_aux.basis, by decide, ?_⟩
  decide +kernel
