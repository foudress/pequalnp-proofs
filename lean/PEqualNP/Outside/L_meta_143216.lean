import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143216_aux

theorem PEqualNP.Outside.L_meta_143216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250066897999035120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143216_aux.witness, PEqualNP.Outside.L_meta_143216_aux.basis, by decide, ?_⟩
  decide +kernel
