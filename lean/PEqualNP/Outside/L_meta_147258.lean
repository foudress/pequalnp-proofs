import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147258_aux

theorem PEqualNP.Outside.L_meta_147258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881218757247565824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147258_aux.witness, PEqualNP.Outside.L_meta_147258_aux.basis, by decide, ?_⟩
  decide +kernel
