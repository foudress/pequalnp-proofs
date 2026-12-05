import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143891_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143891_aux

theorem PEqualNP.Outside.L_meta_143891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967439252258816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143891_aux.witness, PEqualNP.Outside.L_meta_143891_aux.basis, by decide, ?_⟩
  decide +kernel
