#!/usr/bin/env python3
"""Exact rational certificate for the N=6,7 two-particle purity branches."""
import argparse
from fractions import Fraction as Fr

def check_case(particles, kappa, price, cap, split, limit, prior):
    z_bound = cap + 2*particles
    assert 0 < split < 1 and 0 < price <= Fr(1,2)
    assert split*(2-split)*kappa >= 2*price*(1-price)*cap
    constant = kappa / (2*price*(1-price))
    slope = 4*(price/kappa+split/cap)/(1-price)
    if limit is None:
        constant += 2
        slope -= 6/z_bound
    else:
        assert particles == 6 and Fr(1,2) <= limit <= 1
        assert (prior-3)**2 >= 9-8*limit**2 and prior >= 3
        constant += limit + limit**2
    target = 2*(particles-1)
    penalty = target/z_bound**2
    assert 0 < slope < 4
    radius = constant/(4-slope)
    assert 1 > penalty*radius
    assert slope > penalty*(constant+2*slope*radius)
    upper = (constant+slope*radius)*(1-penalty*radius)
    print('N, h, constant, slope, radius, upper, exact slack:',particles,cap,
          constant,slope,radius,float(upper),target-upper,flush=True)
    assert target-upper > 0

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true',required=True)
    parser.parse_args()
    branches = [
        ('5.46', '.544', None, None),
        ('5.58', '.564', '.61', '5.46'),
        ('6', '.64', '.55', '5.58'),
    ]
    for cap, split, limit, prior in branches:
        check_case(6,Fr(11,4),Fr(11,40),Fr(cap),Fr(split),
                   Fr(limit) if limit else None, Fr(prior) if prior else None)
    check_case(7,Fr(7,2),Fr(3,10),Fr(7),Fr(3,5),None,None)
    print('PASS all branches')

if __name__ == '__main__':
    main()
