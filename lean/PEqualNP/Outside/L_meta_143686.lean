import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143686_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143686_aux

theorem PEqualNP.Outside.L_meta_143686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866615106812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143686_aux.witness, PEqualNP.Outside.L_meta_143686_aux.basis, by decide, ?_⟩
  decide +kernel
