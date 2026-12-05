import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147763_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147763_aux

theorem PEqualNP.Outside.L_meta_147763 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746937716240010240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147763_aux.witness, PEqualNP.Outside.L_meta_147763_aux.basis, by decide, ?_⟩
  decide +kernel
