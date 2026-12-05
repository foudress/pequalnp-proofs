import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141897_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141897_aux

theorem PEqualNP.Outside.L_meta_141897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269307516734464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141897_aux.witness, PEqualNP.Outside.L_meta_141897_aux.basis, by decide, ?_⟩
  decide +kernel
