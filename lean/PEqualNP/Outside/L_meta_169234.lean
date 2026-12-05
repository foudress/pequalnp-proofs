import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169234_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169234_aux

theorem PEqualNP.Outside.L_meta_169234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149477682707955712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169234_aux.witness, PEqualNP.Outside.L_meta_169234_aux.basis, by decide, ?_⟩
  decide +kernel
