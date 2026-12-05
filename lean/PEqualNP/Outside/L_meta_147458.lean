import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147458_aux

theorem PEqualNP.Outside.L_meta_147458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433233068666912735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147458_aux.witness, PEqualNP.Outside.L_meta_147458_aux.basis, by decide, ?_⟩
  decide +kernel
