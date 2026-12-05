import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161032_aux

theorem PEqualNP.Outside.L_meta_161032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419946780606123008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_161032_aux.witness, PEqualNP.Outside.L_meta_161032_aux.basis, by decide, ?_⟩
  decide +kernel
