import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169616_aux

theorem PEqualNP.Outside.L_meta_169616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220394971441598223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169616_aux.witness, PEqualNP.Outside.L_meta_169616_aux.basis, by decide, ?_⟩
  decide +kernel
