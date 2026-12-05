import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141694_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141694_aux

theorem PEqualNP.Outside.L_meta_141694 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966855992344576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141694_aux.witness, PEqualNP.Outside.L_meta_141694_aux.basis, by decide, ?_⟩
  decide +kernel
