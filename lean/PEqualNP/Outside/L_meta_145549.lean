import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145549_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145549_aux

theorem PEqualNP.Outside.L_meta_145549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578662051394355199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145549_aux.witness, PEqualNP.Outside.L_meta_145549_aux.basis, by decide, ?_⟩
  decide +kernel
