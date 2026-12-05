import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 7]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169093_aux

theorem PEqualNP.Outside.L_meta_169093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506377898446750724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169093_aux.witness, PEqualNP.Outside.L_meta_169093_aux.basis, by decide, ?_⟩
  decide +kernel
