import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141865_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141865_aux

theorem PEqualNP.Outside.L_meta_141865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223372034707292159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141865_aux.witness, PEqualNP.Outside.L_meta_141865_aux.basis, by decide, ?_⟩
  decide +kernel
