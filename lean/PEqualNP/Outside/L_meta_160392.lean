import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [6, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160392_aux

theorem PEqualNP.Outside.L_meta_160392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38281180957114368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160392_aux.witness, PEqualNP.Outside.L_meta_160392_aux.basis, by decide, ?_⟩
  decide +kernel
