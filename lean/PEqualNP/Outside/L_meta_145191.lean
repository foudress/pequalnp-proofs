import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145191_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145191_aux

theorem PEqualNP.Outside.L_meta_145191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213826507157552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_145191_aux.witness, PEqualNP.Outside.L_meta_145191_aux.basis, by decide, ?_⟩
  decide +kernel
